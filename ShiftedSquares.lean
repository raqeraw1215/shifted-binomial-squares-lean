import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# A sharp threshold for shifted rising-binomial squares

Zhi-Wei Sun, A family of polynomials and related congruences and series,
Conjecture 1.1(i), second family, m = 2. https://arxiv.org/abs/2505.02767v4

Lean 4.24.0 and Mathlib v4.24.0. This file has no local imports.
The theorem SunSquare.Shift.sharp_threshold characterizes every offset c ≥ 0.
SunSquare.Shift.all_iff_top reduces the full inequality to the leading coefficient.
SunSquare.Shift.through_twice_row holds without the leading-coefficient condition.
The case c = 0 is proved first, as SunSquare.sun_square. All polynomials live in ℤ[X].
For related results on c = 0 and on scalar thresholds see the accompanying paper.
All auxiliary divisions in the upper range are in ℚ.
-/

/-! ## Integer polynomial and exact convolution -/

section

/-! Integer coefficients and exact finite convolutions for Sun's truncated square polynomial. -/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace SunSquare

noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), monomial k (((n + k).choose k : ℤ) ^ 2)

noncomputable def D (n : ℕ) : ℤ[X] := P (n - 1) * P (n + 1) - P n ^ 2

def a (n k : ℕ) : ℤ :=
  if k ≤ n then ((n + k).choose k : ℤ) ^ 2 else 0

def conv (r s d : ℕ) : ℤ :=
  ∑ j ∈ range (d + 1), a r j * a s (d - j)

def Conjecture : Prop := ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 0 ≤ (D n).coeff d

theorem coeff_P (n k : ℕ) : (P n).coeff k = a n k := by
  simp only [P, finset_sum_coeff, coeff_monomial, a]
  simp [Finset.sum_ite_eq', Nat.lt_succ_iff]

theorem coeff_product (r s d : ℕ) : (P r * P s).coeff d = conv r s d := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_P, conv]

theorem coeff_D (n d : ℕ) : (D n).coeff d = conv (n - 1) (n + 1) d - conv n n d := by
  simp only [D, coeff_sub, pow_two, coeff_product]

theorem conjecture_iff : Conjecture ↔
    ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, conv n n d ≤ conv (n - 1) (n + 1) d := by
  simp [Conjecture, coeff_D]

theorem coeff_D_zero (n : ℕ) : (D n).coeff 0 = 0 := by
  simp [coeff_D, conv, a]

theorem conv_above (r s d : ℕ) (hd : r + s < d) : conv r s d = 0 := by
  apply sum_eq_zero
  intro j hj
  by_cases h : j ≤ r
  · have : ¬d - j ≤ s := by omega
    simp [a, this]
  · simp [a, h]

theorem coeff_D_above (n d : ℕ) (hn : 1 ≤ n) (hd : 2 * n < d) : (D n).coeff d = 0 := by
  rw [coeff_D, conv_above _ _ _ (by omega), conv_above _ _ _ (by omega), sub_self]

end SunSquare

end

/-! ## Degrees 0 through n, including the missing endpoint at d = n -/

section

open scoped BigOperators Polynomial
open Finset Polynomial

namespace SunSquare.LowProof

private def raw (n i : ℕ) : ℤ := (n+i).choose i

private theorem raw_row (n i : ℕ) :
    ((n:ℤ)+1) * raw (n+1) i = ((n:ℤ)+i+1)*raw n i := by
  have h := Nat.choose_mul_succ_eq (n+i) i
  have hj : n+i+1-i=n+1 := by omega
  rw [hj, show n+i+1=n+1+i by omega] at h
  unfold raw
  exact_mod_cast (by simpa [Nat.mul_comm, Nat.add_right_comm] using h.symm :
    (n+1)* (n+1+i).choose i = (n+i+1)*(n+i).choose i)

private def b (n i : ℕ) := raw (n-1) i

private theorem b_row (n i : ℕ) (hn : 1 ≤ n) :
    (n:ℤ)*raw n i = ((n:ℤ)+i)*b n i := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  simpa [b, add_assoc, add_comm, add_left_comm] using raw_row u i

private theorem b_shift (n i : ℕ) (hn : 1 ≤ n) :
    ((i:ℤ)+1)*b n (i+1) = ((n:ℤ)+i)*b n i := by
  have h := Nat.succ_mul_choose_eq (n-1+i) i
  have hx : (n-1+i).succ=n+i := by omega
  rw [hx] at h
  unfold b raw
  rw [show n-1+(i+1)=n+i by omega]
  exact_mod_cast (by simpa [Nat.mul_comm] using h.symm :
    (i+1)*(n+i).choose (i+1)=(n+i)*(n-1+i).choose i)

private def wt (n i j : ℕ) := (b n i * b n j)^2

private def scale (n : ℤ) := n^4*(n+1)^2

private theorem sq_hi (n i j : ℕ) (hn : 1 ≤ n) :
    scale n * (b n i ^2 * raw (n+1) j ^2) =
      wt n i j * ((n:ℤ)*((n:ℤ)+j)*((n:ℤ)+j+1))^2 := by
  have hr := raw_row n j
  have hb := b_row n j hn
  calc
    _ = (b n i * (n:ℤ) * ((n:ℤ)*(((n:ℤ)+1)*raw (n+1) j)))^2 := by unfold scale; ring
    _ = _ := by rw [hr, show (n:ℤ)*(((n:ℤ)+j+1)*raw n j) = ((n:ℤ)+j+1)*((n:ℤ)*raw n j) by ring,hb]; unfold wt; ring

private theorem sq_mid (n i j : ℕ) (hn : 1 ≤ n) :
    scale n * (raw n i ^2 * raw n j ^2) =
      wt n i j * (((n:ℤ)+1)*((n:ℤ)+i)*((n:ℤ)+j))^2 := by
  calc
    _ = (((n:ℤ)+1)*((n:ℤ)*raw n i)*((n:ℤ)*raw n j))^2 := by unfold scale; ring
    _ = _ := by rw [b_row n i hn, b_row n j hn]; unfold wt; ring

private def q (n d : ℤ) := 2*n*d+d+4*n^2+4*n

private def flux (n i j : ℤ) :=
  ((n+i)*j)^2*(i-j+1) - (i*(n+j))^2*(i-j-1)

private def posTerm (n _i j : ℤ) := (n*(n+j)*(n+j+1))^2
private def midTerm (n i j : ℤ) := ((n+1)*(n+i)*(n+j))^2

private theorem cert (n i j : ℤ) (hn : 0 ≤ n) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hd : i+j ≤ n) :
    0 ≤ (i+j)*(posTerm n i j + posTerm n j i - 2*midTerm n i j) + q n (i+j)*flux n i j := by
  let d := i+j
  have hd0 : 0 ≤ d := by dsimp [d]; omega
  have hd1 : 0 ≤ n-d := by dsimp [d]; omega
  have hd2 : 0 ≤ 2*n-d := by dsimp [d]; omega
  have h := show 0 ≤ 2*n*(d+2*n)*((n-d)*(d+2*n)+(2*n-d))*(i-j)^2 +
      2*n*(2*d*n+d+4*n^2+5*n+1)*(i-j)^4 by positivity
  have hId : 4 * ((i+j)*(posTerm n i j+posTerm n j i-2*midTerm n i j)+q n (i+j)*flux n i j) =
      2*n*(d+2*n)*((n-d)*(d+2*n)+(2*n-d))*(i-j)^2 +
      2*n*(2*d*n+d+4*n^2+5*n+1)*(i-j)^4 := by
    unfold posTerm midTerm q flux; dsimp [d]; ring
  linarith only [h,hId]

private theorem cert_end (n : ℤ) (hn : 1 ≤ n) :
    0 ≤ n*(posTerm n 0 n - 2*midTerm n n 0) + q n n*flux n n 0 := by
  have hid : n*(posTerm n 0 n-2*midTerm n n 0)+q n n*flux n n 0 =
      n^5*(2*n^2+n+1) := by unfold posTerm midTerm q flux; ring
  rw [hid]; positivity

private def term (n i j : ℕ) :=
  a (n-1) i * a (n+1) j + a (n-1) j * a (n+1) i - 2 * (a n i * a n j)

private theorem scaled_hi (n i j : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) (hj : j ≤ n) :
    scale n * (a (n-1) i * a (n+1) j) =
    wt n i j * (if i=n then 0 else posTerm n i j) := by
  by_cases h : i=n
  · have hx : ¬ i ≤ n-1 := by omega
    simp [h, a, show ¬n≤n-1 by omega]
  · have ht : i ≤ n-1 := by omega
    simp only [a, if_pos ht, if_pos (show j≤n+1 by omega), if_neg h]
    exact sq_hi n i j hn

private theorem scaled_mid (n i j : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) (hj : j ≤ n) :
    scale n * (a n i * a n j) = wt n i j * midTerm n i j := by
  simp only [a, if_pos hi, if_pos hj]
  exact sq_mid n i j hn

private theorem local_nonneg (n i j : ℕ) (hn : 1 ≤ n) (hd : i+j ≤ n) :
    0 ≤ ((i:ℤ)+j)*scale n*term n i j + q n ((i:ℤ)+j)*(wt n i j*flux n i j) := by
  have hi : i ≤ n := by omega
  have hj : j ≤ n := by omega
  have h₁ := scaled_hi n i j hn hi hj
  have h₂ := scaled_hi n j i hn hj hi
  have h₃ := scaled_mid n i j hn hi hj
  rw [show wt n j i = wt n i j by unfold wt; rw [mul_comm]] at h₂
  have hform : ((i:ℤ)+j)*scale n*term n i j + q n ((i:ℤ)+j)*(wt n i j*flux n i j) =
      wt n i j * (((i:ℤ)+j)*((if i=n then 0 else posTerm n i j)+(if j=n then 0 else posTerm n j i)-2*midTerm n i j)+q n ((i:ℤ)+j)*flux n i j) := by
    unfold term
    linear_combination ((i:ℤ)+j)*(h₁+h₂-2*h₃)
  rw [hform]
  apply mul_nonneg (sq_nonneg _)
  have hnz : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  by_cases h : i=n
  · subst i
    obtain rfl : j=0 := by omega
    simpa [Nat.ne_of_lt (show 0<n by omega)] using cert_end n hnz
  by_cases h' : j=n
  · subst j
    obtain rfl : i=0 := by omega
    simp [Nat.ne_of_lt (show 0<n by omega)]
    have hh := cert_end n hnz
    convert hh using 1
    unfold flux midTerm
    ring
  · simp only [if_neg h, if_neg h']
    exact cert n i j (by positivity) (by positivity) (by positivity) (by exact_mod_cast hd)

private def edgeFlux (n d i : ℕ) : ℤ :=
  let j := d-i
  if i≤d then wt n i j * ((i:ℤ)*((n:ℤ)+j))^2*((i:ℤ)-j-1) else 0

private theorem flux_step (n d i : ℕ) (hn : 1 ≤ n) (hi : i ≤ d) :
    wt n i (d-i)*flux n i (d-i:ℕ) = edgeFlux n d (i+1) - edgeFlux n d i := by
  by_cases ht : i=d
  · subst i
    simp [edgeFlux, flux, wt, mul_assoc]
  have hi' : i+1 ≤ d := by omega
  obtain ⟨j,hj⟩ : ∃ j, d=i+j+1 := ⟨d-i-1,by omega⟩
  subst d
  have h₁ := b_shift n i hn
  have h₂ := b_shift n j hn
  have hw : wt n i (j+1) * ((((n:ℤ)+i)*((j:ℤ)+1))^2) =
      wt n (i+1) j * ((((i:ℤ)+1)*((n:ℤ)+j))^2) := by
    calc
      _ = ((((n:ℤ)+i)*b n i)*(((j:ℤ)+1)*b n (j+1)))^2 := by unfold wt; ring
      _ = _ := by rw [←h₁,h₂]; unfold wt; ring
  simp only [edgeFlux, if_pos hi, if_pos hi', show i+j+1-i=j+1 by omega,
    show i+j+1-(i+1)=j by omega, flux, Nat.cast_add, Nat.cast_one]
  linear_combination ((i:ℤ)-j)*hw

private theorem flux_sum (n d : ℕ) (hn : 1≤n) :
    (∑ i ∈ range (d+1), wt n i (d-i)*flux n i (d-i:ℕ)) = 0 := by
  calc
    _ = ∑ i ∈ range (d+1), (edgeFlux n d (i+1) - edgeFlux n d i) :=
      sum_congr rfl fun i hi => flux_step n d i hn (by simp at hi; omega)
    _ = edgeFlux n d (d+1) - edgeFlux n d 0 := by
      generalize d+1=k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; ring
    _ = 0 := by simp [edgeFlux]

private theorem sum_term (n d : ℕ) :
    (∑ i ∈ range (d+1), term n i (d-i)) =
      2 * (D n).coeff d := by
  have hreflect : (∑ i ∈ range (d+1), a (n-1) (d-i)*a (n+1) i) =
      ∑ i ∈ range (d+1), a (n-1) i*a (n+1) (d-i) := by
    rw [←Finset.sum_range_reflect (fun i => a (n-1) i*a (n+1) (d-i)) (d+1)]
    apply sum_congr rfl
    intro i hi
    have hb : i≤d := by simp at hi; omega
    simp [Nat.sub_sub_self hb]
  simp only [term, sum_sub_distrib, sum_add_distrib, ←mul_sum, hreflect, coeff_D, conv]
  ring

end SunSquare.LowProof

namespace SunSquare

open LowProof in
theorem low (n d : ℕ) (hn : 1≤n) (hd : d≤n) : 0 ≤ (D n).coeff d := by
  by_cases h : d=0
  · simp [h, coeff_D_zero]
  have hs : 0 ≤ ∑ i ∈ range (d+1),
      ((d:ℤ)*scale n*term n i (d-i) + q n d*(wt n i (d-i)*flux n i (d-i:ℕ))) := by
    apply sum_nonneg
    intro i hi
    have hi' : i ≤ d := by simp at hi; omega
    have hsum : i+(d-i)=d := by omega
    have hcast : (i:ℤ)+(d-i:ℕ)=d := by exact_mod_cast hsum
    simpa only [hcast] using local_nonneg n i (d-i) hn (by omega)
  rw [sum_add_distrib, ←mul_sum, ←mul_sum, flux_sum n d hn, mul_zero, add_zero, sum_term] at hs
  have hg : 0 < (d:ℤ)*scale n := by
    have hp : 0 < (d:ℤ) := by exact_mod_cast (show 0<d by omega)
    have hp' : 0 < (n:ℤ) := by exact_mod_cast (show 0<n by omega)
    unfold scale; positivity
  have htwo := nonneg_of_mul_nonneg_right hs hg
  omega

end SunSquare

end

/-! ## Rational weights, local difference and boundary term -/

section

open Finset
open scoped BigOperators

namespace SunSquare.WZ

def raw (n k : ℕ) : ℚ := ((n+k).choose k : ℚ)^2
def u (n k : ℕ) : ℚ := raw (n-1) k
def W (n i j : ℕ) : ℚ := u n i * u n j

def Dsym (n i j : ℕ) : ℚ :=
  let x := (n : ℚ) + i
  let y := (n : ℚ) + j
  (n : ℚ)^2 * (x^2*(x+1)^2 + y^2*(y+1)^2) - 2*(n+1 : ℚ)^2*x^2*y^2

def G (n i j : ℕ) (H : ℕ → ℕ → ℚ) : ℚ :=
  ((n : ℚ)+i)^2*(j : ℚ)^2*((i : ℚ)-j+1)*H (i+1) j -
    (i : ℚ)^2*((n : ℚ)+j)^2*((i : ℚ)-j-1)*H i (j+1)

def edge (n a : ℕ) : ℚ :=
  (n : ℚ)^2 * (((a : ℚ)*4*n*(2*n+1)/(n+a-1))^2 -
    ((n : ℚ)+a+1)^2*(n+a)^2)

def boundary (n d a b : ℕ) (H : ℕ → ℕ → ℚ) : ℚ :=
  -((b : ℚ)-a+1)*a^2*((n : ℚ)+b)^2*H a (b+1) +
    if n ≤ d then edge n a else 0

theorem u_step (n k : ℕ) (hn : 1 ≤ n) :
    ((k : ℚ)+1)^2 * u n (k+1) = ((n : ℚ)+k)^2 * u n k := by
  have h := Nat.succ_mul_choose_eq (n-1+k) k
  have he : (n-1+k).succ = n+k := by omega
  rw [he] at h
  have hh : ((n : ℚ)+k) * ((n-1+k).choose k : ℚ) =
      ((n+k).choose (k+1) : ℚ)*((k : ℚ)+1) := by exact_mod_cast h
  simp only [u, raw, show n-1+(k+1)=n+k by omega]
  linear_combination -(((n : ℚ)+k) * ((n-1+k).choose k : ℚ) +
    ((n+k).choose (k+1) : ℚ)*((k : ℚ)+1)) * hh

end SunSquare.WZ

end

/-! ## Symmetrization and finite telescoping with both endpoints -/

section

open Finset
open scoped BigOperators
namespace SunSquare.WZ

private theorem raw_row (n k : ℕ) :
    ((n : ℚ)+1)^2 * raw (n+1) k = ((n : ℚ)+k+1)^2 * raw n k := by
  have h := Nat.choose_mul_succ_eq (n+k) k
  rw [show n+k+1-k=n+1 by omega, show n+k+1=n+1+k by omega] at h
  have hh : (((n+k).choose k : ℚ))*((n : ℚ)+k+1) =
      (((n+1+k).choose k : ℚ))*((n : ℚ)+1) := by exact_mod_cast (by simpa only [Nat.add_right_comm n 1 k] using h : (n+k).choose k*(n+k+1) = (n+1+k).choose k*(n+1))
  dsimp [raw]
  linear_combination -(((n+k).choose k : ℚ)*((n : ℚ)+k+1) +
    ((n+1+k).choose k : ℚ)*((n : ℚ)+1)) * hh

private theorem raw_mid (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℚ)^2 * raw n k = ((n : ℚ)+k)^2 * u n k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simpa [u, Nat.succ_eq_add_one, add_right_comm] using raw_row m k

private theorem raw_high (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℚ)^2*(n+1)^2 * raw (n+1) k =
      ((n : ℚ)+k)^2*((n : ℚ)+k+1)^2*u n k := by
  linear_combination (n : ℚ)^2 * raw_row n k + ((n : ℚ)+k+1)^2 * raw_mid n k hn

private theorem conv_Icc (r s d : ℕ) : (conv r s d : ℚ) =
    ∑ i ∈ Icc (d-s) (min r d), raw r i * raw s (d-i) := by
  unfold conv
  push_cast
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    simp only [mem_Icc, le_min_iff] at hi
    exact mem_range.mpr (by omega)
  · intro i hi
    simp only [mem_sdiff, mem_range, mem_Icc, le_min_iff] at hi
    by_cases h : i ≤ r
    · have h' : ¬ d-i ≤ s := by omega
      simp [a, h']
    · simp [a, h]
  · intro i hi
    simp only [mem_Icc, le_min_iff] at hi
    have h : d-i ≤ s := by omega
    simp [raw, a, hi.2.1, h]

private theorem reflect (a b d : ℕ) (hab : a+b=d) (F : ℕ → ℕ → ℚ) :
    (∑ i ∈ Icc a b, F (d-i) i) = ∑ i ∈ Icc a b, F i (d-i) := by
  apply Finset.sum_nbij' (fun i ↦ d-i) (fun i ↦ d-i)
  all_goals simp only [mem_Icc]
  all_goals intros; first | omega | congr 1; omega

private theorem cancel_adj (a b : ℕ) (hab : a ≤ b) (A B : ℕ → ℚ)
    (h : ∀ i, a ≤ i → i < b → A i = B (i+1)) :
    (∑ i ∈ Icc a b, (A i-B i)) = A b-B a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Icc_succ_top (by omega), ih (fun i hi hj ↦ h i hi (by omega)), h b hab (by omega)]
    ring

private def leftF (n i j : ℕ) (H : ℕ → ℕ → ℚ) : ℚ :=
  W n i j * i^2 * ((n : ℚ)+j)^2 * ((i : ℚ)-j-1) * H i (j+1)
private def rightF (n i j : ℕ) (H : ℕ → ℕ → ℚ) : ℚ :=
  W n i j * ((n : ℚ)+i)^2 * j^2 * ((i : ℚ)-j+1) * H (i+1) j

private theorem flux_adj (n i j : ℕ) (hn : 1 ≤ n) (H : ℕ → ℕ → ℚ) :
    rightF n i (j+1) H = leftF n (i+1) j H := by
  have h := u_step n i hn
  have k := u_step n j hn
  simp only [rightF, leftF, W, Nat.cast_add, Nat.cast_one]
  calc
    _ = (u n i * ((n : ℚ)+i)^2) * (((j : ℚ)+1)^2 * u n (j+1)) *
        ((i : ℚ)-j) * H (i+1) (j+1) := by ring
    _ = _ := by rw [k, mul_comm (u n i), ← h]; ring

theorem sum_G (n d a b : ℕ) (hn : 1 ≤ n) (hab : a ≤ b) (hd : a+b=d)
    (H : ℕ → ℕ → ℚ) (hs : ∀ i j, H i j = H j i) :
    (∑ i ∈ Icc a b, W n i (d-i)*G n i (d-i) H) =
        2*W n a b*((b : ℚ)-a+1)*a^2*((n : ℚ)+b)^2*H a (b+1) := by
  let A := fun i ↦ rightF n i (d-i) H
  let B := fun i ↦ leftF n i (d-i) H
  have hadj (i : ℕ) (_ : a ≤ i) (hi : i < b) : A i = B (i+1) := by
    dsimp [A,B]
    rw [show d-i=(d-(i+1))+1 by omega]
    exact flux_adj n i _ hn H
  calc
    _ = ∑ i ∈ Icc a b, (A i-B i) := by
      apply sum_congr rfl; intro i hi
      dsimp [G,A,B,rightF,leftF]; ring
    _ = A b-B a := cancel_adj a b hab A B hadj
    _ = _ := by
      dsimp [A,B,rightF,leftF,W]
      rw [show d-b=a by omega, show d-a=b by omega, hs (b+1) a]
      ring

private def posTerm (n i j : ℕ) : ℚ := u n i * raw (n+1) j
private def midTerm (n i j : ℕ) : ℚ := raw n i * raw n j
private def scale (n : ℕ) : ℚ := 2*(n : ℚ)^4*(n+1)^2

private theorem shifted_sum (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ 2*n)
    (f : ℕ → ℚ) :
    (∑ i ∈ Icc (d-(n+1)) (min (n-1) d), f i) =
      (∑ i ∈ Icc (d-n) (min n d), f i) +
      (if n < d then f (d-n-1) else 0) - (if n ≤ d then f n else 0) := by
  by_cases h : n ≤ d
  · simp only [min_eq_left (by omega : n-1 ≤ d), min_eq_left h, if_pos h]
    have he := sum_Icc_succ_top (show d-n ≤ (n-1)+1 by omega) f
    rw [show n-1+1=n by omega] at he
    rw [he]
    by_cases h' : n < d
    · rw [if_pos h', ← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc]
      rw [sum_eq_sum_Ico_succ_bot (by omega : d-(n+1) < n-1+1)]
      rw [show d-(n+1)+1=d-n by omega, show d-(n+1)=d-n-1 by omega]
      ring
    · simp [h', show d-(n+1)=d-n by omega]
  · have h' : ¬ n < d := by omega
    simp [h,h',min_eq_right (by omega : d ≤ n-1),min_eq_right (by omega : d ≤ n),
      show d-(n+1)=d-n by omega]

private theorem scaled_pos (n i j : ℕ) (hn : 1 ≤ n) :
    scale n * posTerm n i j =
    2 * W n i j * (n : ℚ)^2 * ((n : ℚ)+j)^2 * ((n : ℚ)+j+1)^2 := by
  dsimp [scale,posTerm,W]
  linear_combination 2*(n : ℚ)^2*u n i * raw_high n j hn

private theorem scaled_mid (n i j : ℕ) (hn : 1 ≤ n) :
    scale n * midTerm n i j =
      2 * W n i j * ((n : ℚ)+1)^2 * ((n : ℚ)+i)^2 * ((n : ℚ)+j)^2 := by
  dsimp [scale,midTerm,W]
  linear_combination 2*((n : ℚ)+1)^2*(n : ℚ)^2*raw n j * raw_mid n i hn +
    2*((n : ℚ)+1)^2*((n : ℚ)+i)^2*u n i * raw_mid n j hn

private theorem scaled_extra (n a : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    scale n * posTerm n (a-1) (n+1) =
      2*W n a n*(n : ℚ)^2*((a : ℚ)*4*n*(2*n+1)/(n+a-1))^2 := by
  have h := u_step n (a-1) hn
  rw [show a-1+1=a by omega, Nat.cast_sub (by omega : 1 ≤ a)] at h
  push_cast at h
  have hs : ((n : ℚ)+a-1)^2*u n (a-1) = (a : ℚ)^2*u n a := by
    linear_combination -h
  have ht : ((n : ℚ)+1)^2*u n (n+1) = (2*(n : ℚ))^2*u n n := by
    rw [u_step n n hn, two_mul]
  have hden : (n : ℚ)+a-1 ≠ 0 := by
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  rw [scaled_pos _ _ _ hn]
  dsimp [W]
  push_cast
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hden)]
  linear_combination 8*(n : ℚ)^2*(2*n+1)^2*((n : ℚ)+1)^2*u n (n+1) * hs +
    8*(n : ℚ)^2*(2*n+1)^2*(a : ℚ)^2*u n a * ht

private theorem extra_identity (n d : ℕ) (hn : 1 ≤ n) :
    scale n * ((if n < d then posTerm n (d-n-1) (d-(d-n-1)) else 0) -
      (if n ≤ d then posTerm n n (d-n) else 0)) =
    2*W n (d-n) (min n d)*(if n ≤ d then edge n (d-n) else 0) := by
  by_cases h : n ≤ d
  · rw [if_pos h, if_pos h, min_eq_left h, mul_sub, scaled_pos _ _ _ hn]
    by_cases h' : n < d
    · rw [if_pos h', show d-(d-n-1)=n+1 by omega, scaled_extra _ _ hn (by omega)]
      dsimp [W,edge]; ring
    · rw [if_neg h', show d-n=0 by omega]
      simp [W,edge]
      ring
  · simp [h,show ¬n<d by omega]

private theorem sym_sum (n a b d : ℕ) (hn : 1 ≤ n) (hab : a+b=d) :
    (∑ i ∈ Icc a b, W n i (d-i) * Dsym n i (d-i)) =
    scale n * ((∑ i ∈ Icc a b, posTerm n i (d-i)) -
      ∑ i ∈ Icc a b, midTerm n i (d-i)) := by
  have h (i j : ℕ) : W n i j * Dsym n i j =
      (1/2 : ℚ) * (scale n * posTerm n i j + scale n * posTerm n j i) -
        scale n * midTerm n i j := by
    simp only [scaled_pos _ _ _ hn, scaled_mid _ _ _ hn, Dsym, W]
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [reflect a b d hab (posTerm n)]
  ring

theorem certificate_identity (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ 2*n)
    (H : ℕ → ℕ → ℚ) (hs : ∀ i j, H i j = H j i) :
    2*(n : ℚ)^4*(n+1)^2*((D n).coeff d : ℚ) =
      (∑ i ∈ Icc (d-n) (min n d), W n i (d-i)*(Dsym n i (d-i)+G n i (d-i) H)) +
      2*W n (d-n) (min n d)*boundary n d (d-n) (min n d) H := by
  have hab : d-n+min n d=d := by omega
  have hle : d-n ≤ min n d := by omega
  change scale n * ((D n).coeff d : ℚ) = _
  rw [coeff_D, Int.cast_sub, conv_Icc, conv_Icc]
  change scale n * ((∑ i ∈ Icc (d-(n+1)) (min (n-1) d), posTerm n i (d-i)) -
    ∑ i ∈ Icc (d-n) (min n d), midTerm n i (d-i)) = _
  rw [shifted_sum n d hn hd]
  simp_rw [mul_add (W _ _ _)]
  rw [sum_add_distrib, sym_sum n _ _ _ hn hab, sum_G n d _ _ hn hle hab H hs]
  have he := extra_identity n d hn
  dsimp only [boundary]
  linear_combination he

end SunSquare.WZ

end

/-! ## The minimum weight occurs at the ends -/

section

namespace SunSquare.WZ

private theorem W_step_le (n i j : ℕ) (hn : 1 ≤ n) (hij : i ≤ j) :
    W n i (j+1) ≤ W n (i+1) j := by
  have hu (k : ℕ) : 0 ≤ u n k := by unfold u raw; positivity
  have hL : ((i : ℚ)+1)^2*((j : ℚ)+1)^2*W n i (j+1) =
      (((i : ℚ)+1)*(n+j : ℚ))^2*W n i j := by
    unfold W
    linear_combination (((i : ℚ)+1)^2*u n i) * u_step n j hn
  have hR : ((i : ℚ)+1)^2*((j : ℚ)+1)^2*W n (i+1) j =
      (((j : ℚ)+1)*(n+i : ℚ))^2*W n i j := by
    unfold W
    linear_combination (((j : ℚ)+1)^2*u n j) * u_step n i hn
  have hh : ((i : ℚ)+1)*(n+j : ℚ) ≤ ((j : ℚ)+1)*(n+i : ℚ) := by
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hij' : (i : ℚ) ≤ j := by exact_mod_cast hij
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hij')]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ ((i : ℚ)+1)*(n+j : ℚ)) hh 2
  have hw : 0 ≤ W n i j := mul_nonneg (hu _) (hu _)
  have hmul := mul_le_mul_of_nonneg_right hs hw
  rw [← hL, ← hR] at hmul
  exact le_of_mul_le_mul_left hmul (by positivity)

private theorem W_spread (n a k j : ℕ) (hn : 1 ≤ n) (hij : a+k ≤ j) :
    W n a (j+k) ≤ W n (a+k) j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (j+1) (by omega)
    rw [show j+1+k = j+(k+1) by omega] at h₁
    exact h₁.trans (W_step_le n (a+k) j hn (by omega))

theorem W_min (n a i j : ℕ) (hn : 1 ≤ n) (hai : a ≤ i)
    (haj : a ≤ j) (hs : i+j = a+n) : W n a n ≤ W n i j := by
  rcases le_total i j with hij | hji
  · have h := W_spread n a (i-a) j hn (by omega)
    rwa [show j+(i-a) = n by omega, show a+(i-a) = i by omega] at h
  · have h := W_spread n a (j-a) i hn (by omega)
    rw [show i+(j-a) = n by omega, show a+(j-a) = j by omega] at h
    simpa only [W, mul_comm] using h

end SunSquare.WZ

end

/-! ## A nonnegative quartic for the upper range -/

section

namespace SunSquare

/-- Scale of the flux on a coefficient with half-degree h. -/
def fluxScale (n h : ℚ) : ℚ := (2*h*n+h+2*n^2+2*n)/h+1

/-- The symmetrized local difference, without its common binomial factor. -/
def localDiff (n i j : ℚ) : ℚ :=
  n^2*((n+i)^2*(n+i+1)^2+(n+j)^2*(n+j+1)^2) -
    2*(n+1)^2*(n+i)^2*(n+j)^2

/-- The discrete divergence applied to the squared distance from the midpoint. -/
def localFlux (n i j : ℚ) : ℚ :=
  (n+i)^2*j^2*(i-j+1) + i^2*(n+j)^2*(j-i+1)

def localQ (n h x : ℚ) : ℚ :=
  localDiff n (h+x) (h-x) + fluxScale n h * localFlux n (h+x) (h-x)

def quarticA (n h : ℚ) : ℚ :=
  2*(8*h*n^2+8*h*n+h+8*n^3+10*n^2+2*n)

def quarticB (n h : ℚ) : ℚ :=
  -2*(8*h^3*n+2*h^3+10*h^2*n^2+4*h^2*n-h*n^2-2*n^4-2*n^3)

def quarticC (n h : ℚ) : ℚ := 2*h^3*(h+n)^2

theorem localQ_expand (n h x : ℚ) (hh : 0 < h) :
    h*localQ n h x = quarticA n h*x^4 + quarticB n h*x^2 + quarticC n h := by
  unfold localQ localDiff localFlux fluxScale quarticA quarticB quarticC
  field_simp [ne_of_gt hh]
  ring

private def discFactor (n h : ℚ) : ℚ :=
  16*h^4 + 32*h^3*n + 8*h^3 + 18*h^2*n^2 + 8*h^2*n - h*n^2 -
    2*n^4 - 2*n^3

private theorem discFactor_nonneg (n h : ℚ) (hlo : n ≤ 2*h) (hhi : h ≤ n) :
    0 ≤ discFactor n h := by
  let u := 2*h-n
  let v := n-h
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have he : discFactor n h =
      64*u^4 + 316*u^3*v + 13*u^3 + 570*u^2*v^2 + 39*u^2*v +
        440*u*v^3 + 32*u*v^2 + 120*v^4 + 4*v^3 := by
    unfold discFactor
    dsimp [u,v]
    ring
  rw [he]
  positivity

theorem localQ_nonneg (n h x : ℚ) (hn : 0 < n) (hlo : n ≤ 2*h) (hhi : h ≤ n) :
    0 ≤ localQ n h x := by
  have hh : 0 < h := by linarith
  have ha : 0 < quarticA n h := by unfold quarticA; positivity
  have hd₁ : 0 ≤ 2*n^2+2*n-2*h^2+h := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ n+h by positivity)]
  have hd₂ := discFactor_nonneg n h hlo hhi
  have he :
      (4*quarticA n h)*(h*localQ n h x) =
        (2*quarticA n h*x^2+quarticB n h)^2 +
        4*n^2*(2*n^2+2*n-2*h^2+h)*discFactor n h := by
    rw [localQ_expand _ _ _ hh]
    unfold quarticA quarticB quarticC discFactor
    ring
  have hp : 0 ≤ (4*quarticA n h)*(h*localQ n h x) := by rw [he]; positivity
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hp (by positivity : 0 < 4*quarticA n h)) hh

theorem localQ_eq (n i j : ℕ) :
    WZ.Dsym n i j +
      WZ.G n i j (fun _ _ => fluxScale n (((i : ℚ)+j)/2)) =
      localQ n (((i : ℚ)+j)/2) (((i : ℚ)-j)/2) := by
  have hi : ((i : ℚ)+j)/2 + ((i : ℚ)-j)/2 = i := by ring
  have hj : ((i : ℚ)+j)/2 - ((i : ℚ)-j)/2 = j := by ring
  unfold localQ
  rw [hi,hj]
  unfold WZ.Dsym WZ.G localDiff localFlux
  ring

end SunSquare

end

/-! ## Exact averages on the centered grid -/

section

open Finset

namespace SunSquare

def quarticMean (A B C r : ℚ) : ℚ :=
  A * (r*(r+2)*(3*r^2+6*r-4)/240) + B * (r*(r+2)/12) + C

private def primitiveQ (A B C x : ℚ) : ℚ :=
  A*(x^5/5 - x^3/6 + 7*x/240) + B*(x^3/3 - x/12) + C*x

private theorem primitiveQ_step (A B C x : ℚ) :
    primitiveQ A B C (x+1/2) - primitiveQ A B C (x-1/2) =
      A*x^4 + B*x^2 + C := by
  unfold primitiveQ
  ring

/-- Center the grid a,…,b, allowing half-integer midpoints. -/
theorem quartic_sum (A B C : ℚ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Icc a b, (A*((i : ℚ)-(a+(b:ℚ))/2)^4 + B*((i : ℚ)-(a+(b:ℚ))/2)^2 + C)) =
      ((b:ℚ)-a+1) * quarticMean A B C (b-a) := by
  let F (i : ℕ) := primitiveQ A B C ((i:ℚ) - (a+(b:ℚ))/2 - 1/2)
  have grid : Icc a b = Ico a (b+1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [grid]
  calc
    _ = ∑ i ∈ Ico a (b+1), (F (i+1) - F i) := by
      refine sum_congr rfl ?_
      intro i _
      dsimp [F]
      push_cast
      rw [show (i:ℚ)+1 - (a+(b:ℚ))/2 - 1/2 = (i:ℚ) - (a+(b:ℚ))/2 + 1/2 by ring,
        primitiveQ_step]
    _ = F (b+1) - F a := sum_Ico_sub F (by omega)
    _ = _ := by
      dsimp [F, primitiveQ, quarticMean]
      push_cast
      ring

end SunSquare

end

/-! ## The endpoint inequality by a square and a positive polynomial -/

section

namespace SunSquare

/-- The exact change at the two ends, including the flux term. -/
def tailCorrection (n a : ℚ) : ℚ :=
  -(n-a+1)*a^2*(n+n)^2*fluxScale n ((a+n)/2) +
    n^2 * ((a*4*n*(2*n+1)/(n+a-1))^2 - (n+a+1)^2*(n+a)^2)

def meanWithEdge (n a : ℚ) : ℚ :=
  let h := (a+n)/2
  (n-a+1) * quarticMean (quarticA n h) (quarticB n h) (quarticC n h) (n-a) +
    2*h*tailCorrection n a

/-- The square extracted from the two highest homogeneous parts. -/
def leadingRoot (a r : ℚ) : ℚ :=
  6*r^2*(a+r)*(2*a+r)*(4*a+3*r) -
    (400*a^4 + 1084*a^3*r + 996*a^2*r^2 + 319*a*r^3 + 9*r^4)

/-- Remaining coefficients, grouped by powers of r with z = a - 1. -/
def residue (z r : ℚ) : ℚ :=
  1251*r^8 +
  (21306*z + 19182)*r^7 +
  (103367*z^2 + 194182*z + 89915)*r^6 +
  (263952*z^3 + 786528*z^2 + 768840*z + 248604)*r^5 +
  (431992*z^4 + 1857232*z^3 + 2912268*z^2 + 1990768*z + 503272)*r^4 +
  (476992*z^5 + 2799920*z^4 + 6250480*z^3 + 6737548*z^2 + 3536816*z + 726640)*r^3 +
  (340208*z^6 + 2604288*z^5 + 7671408*z^4 + 11457784*z^3 +
    9282984*z^2 + 3897600*z + 665072)*r^2 +
  (138880*z^7 + 1336576*z^6 + 4933248*z^5 + 9481184*z^4 +
    10462400*z^3 + 6700128*z^2 + 2318848*z + 335488)*r +
  (24320*z^8 + 286720*z^7 + 1280000*z^6 + 3020800*z^5 +
    4236800*z^4 + 3665920*z^3 + 1925120*z^2 + 563200*z + 70400)

theorem residue_pos (z r : ℚ) (hz : 0 ≤ z) (hr : 0 ≤ r) : 0 < residue z r := by
  unfold residue
  positivity

set_option maxHeartbeats 8000000 in
theorem meanWithEdge_identity (a r : ℚ) (ha : 1 ≤ a) (hr : 0 ≤ r) :
    360*(4*a+3*r)*(2*a+r-1)^2 * meanWithEdge (a+r) a =
      (r+1)*(leadingRoot a r ^ 2 + residue (a-1) r) := by
  have hd : 0 < a + (a+r) := by linarith
  have hd' : 0 < a+r+a-1 := by linarith
  unfold meanWithEdge quarticMean quarticA quarticB quarticC tailCorrection fluxScale
    leadingRoot residue
  dsimp only
  field_simp
  ring

theorem meanWithEdge_pos (n a : ℚ) (ha : 1 ≤ a) (han : a ≤ n) :
    0 < meanWithEdge n a := by
  have hr := sub_nonneg.mpr han
  have he := meanWithEdge_identity a (n-a) ha hr
  rw [show a+(n-a)=n by ring] at he
  have hp := residue_pos (a-1) (n-a) (by linarith) hr
  have h₁ : 0 < 4*a+3*(n-a) := by linarith
  have h₂ : 0 < 2*a+(n-a)-1 := by linarith
  apply pos_of_mul_pos_right _ (show 0 ≤ 360*(4*a+3*(n-a))*(2*a+(n-a)-1)^2 by positivity)
  rw [he]
  positivity

end SunSquare

end

/-! ## From the unweighted inequality to the original weights -/

section

open Finset
namespace SunSquare

/-- On the truncated grid, the unweighted sum covers both boundary corrections. -/
theorem unweighted_pos (n a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    0 < (∑ i ∈ Icc a n, localQ n (((a:ℚ)+n)/2) ((i:ℚ)-((a:ℚ)+n)/2)) +
      2 * tailCorrection n a := by
  let h : ℚ := ((a:ℚ)+n)/2
  have h₁ : (1:ℚ) ≤ a := by exact_mod_cast ha
  have h₂ : (a:ℚ) ≤ n := by exact_mod_cast han
  have hh : 0 < h := by dsimp [h]; linarith
  have hsum : h * (∑ i ∈ Icc a n, localQ n h ((i:ℚ)-h)) =
      ((n:ℚ)-a+1) * quarticMean (quarticA n h) (quarticB n h) (quarticC n h) (n-a) := by
    rw [mul_sum]
    simp_rw [localQ_expand _ _ _ hh]
    exact quartic_sum _ _ _ a n han
  apply pos_of_mul_pos_right _ hh.le
  rw [mul_add, hsum, ← mul_assoc, mul_comm h 2]
  exact meanWithEdge_pos n a h₁ h₂

open WZ

def highScale (n a : ℕ) : ℕ → ℕ → ℚ := fun _ _ => fluxScale n (((a:ℚ)+n)/2)

theorem high_local (n a i : ℕ) (hi : i ≤ n) :
    Dsym n i (a+n-i) + G n i (a+n-i) (highScale n a) =
    localQ n (((a:ℚ)+n)/2) ((i:ℚ)-((a:ℚ)+n)/2) := by
  have he : (i:ℚ) + ((a+n-i:ℕ):ℚ) = (a:ℚ)+n := by
    exact_mod_cast (show i + (a+n-i) = a+n by omega)
  have ht := localQ_eq n i (a+n-i)
  rw [he, show ((i:ℚ) - ((a+n-i:ℕ):ℚ))/2 = (i:ℚ) - ((a:ℚ)+n)/2 by linarith] at ht
  exact ht

theorem weighted_nonneg (n a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    0 ≤ (∑ i ∈ Icc a n, W n i (a+n-i) *
      (Dsym n i (a+n-i) + G n i (a+n-i) (highScale n a))) +
        2 * W n a n * boundary n (a+n) a n (highScale n a) := by
  have hb : boundary n (a+n) a n (highScale n a) = tailCorrection n a := by
    rw [boundary, if_pos (by omega : n ≤ a+n)]
    rfl
  rw [hb]
  have hw : 0 ≤ W n a n := by unfold W u raw; positivity
  have hpos := mul_nonneg hw (unweighted_pos n a ha han).le
  rw [mul_add, mul_sum, ← mul_assoc (W n a n), mul_comm (W n a n) 2] at hpos
  refine hpos.trans (add_le_add_right ?_ _)
  apply sum_le_sum
  intro i hi
  obtain ⟨hai,hin⟩ := mem_Icc.mp hi
  rw [high_local n a i hin]
  have hn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha' : (a:ℚ) ≤ n := by exact_mod_cast han
  have ha₀ : (0:ℚ) ≤ a := by positivity
  exact mul_le_mul_of_nonneg_right
    (W_min n a i (a+n-i) (by omega) hai (by omega) (by omega))
    (localQ_nonneg _ _ _ hn (by linarith) (by linarith))

end SunSquare

end

/-! ## All degrees -/

section

namespace SunSquare

/-- The upper range includes the single-term convolution at degree 2n. -/
theorem high (n d : ℕ) (hn : 1 ≤ n) (hlo : n < d) (hhi : d ≤ 2*n) :
    0 ≤ (D n).coeff d := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a+n := ⟨d-n, by omega⟩
  have he := WZ.certificate_identity n (a+n) hn hhi (highScale n a) (fun _ _ => rfl)
  rw [Nat.add_sub_cancel, min_eq_left (by omega : n ≤ a+n)] at he
  have hp := weighted_nonneg n a (by omega) (by omega)
  rw [← he] at hp
  have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := nonneg_of_mul_nonneg_right hp (by positivity : 0 < 2*(n:ℚ)^4*(n+1)^2)
  exact_mod_cast hh

/-- Sun, Conjecture 1.1(i), rising-binomial family with exponent two. -/
theorem sun_square (n : ℕ) (hn : 1 ≤ n) (d : ℕ) :
    0 ≤ (P (n-1) * P (n+1) - P n ^ 2).coeff d := by
  change 0 ≤ (D n).coeff d
  by_cases hd : d ≤ n
  · exact low n d hn hd
  by_cases ht : d ≤ 2*n
  · exact high n d hn (by omega) ht
  rw [coeff_D_above n d hn (by omega)]

theorem conjecture_proved : Conjecture := sun_square

end SunSquare

end

#print SunSquare.P
#check SunSquare.sun_square
#print axioms SunSquare.low
#print axioms SunSquare.WZ.certificate_identity
#print axioms SunSquare.WZ.W_min
#print axioms SunSquare.localQ_nonneg
#print axioms SunSquare.quartic_sum
#print axioms SunSquare.meanWithEdge_identity
#print axioms SunSquare.weighted_nonneg
#print axioms SunSquare.high
#print axioms SunSquare.sun_square
#print axioms SunSquare.conjecture_proved

/-! ## Shifted cutoffs and exact endpoint corrections -/

section

/-! A two-parameter finite telescoping identity for the rising-binomial square polynomial.
The row n and the truncation b move together in D, but are independently specified. -/

open Finset Polynomial
open scoped BigOperators Polynomial
open SunSquare.WZ

namespace SunSquare.Shift

noncomputable def P (n b : ℕ) : ℤ[X] :=
  ∑ i ∈ range (b+1), monomial i (((n+i).choose i : ℤ)^2)

noncomputable def D (n b : ℕ) : ℤ[X] := P (n-1) (b-1) * P (n+1) (b+1) - P n b ^ 2

theorem P_diagonal (n : ℕ) : P n n = SunSquare.P n := rfl
theorem D_diagonal (n : ℕ) : D n n = SunSquare.D n := rfl

def a (n b i : ℕ) : ℤ := if i ≤ b then ((n+i).choose i : ℤ)^2 else 0

def conv (r b s c d : ℕ) : ℤ :=
  ∑ i ∈ range (d+1), a r b i * a s c (d-i)

theorem coeff_P (n b i : ℕ) : (P n b).coeff i = a n b i := by
  simp only [P, finset_sum_coeff, coeff_monomial, a]
  simp [Finset.sum_ite_eq', Nat.lt_succ_iff]

theorem coeff_product (r b s c d : ℕ) : (P r b * P s c).coeff d = conv r b s c d := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_P, conv]

theorem coeff_D (n b d : ℕ) : (D n b).coeff d =
    conv (n-1) (b-1) (n+1) (b+1) d - conv n b n b d := by
  simp only [D, coeff_sub, pow_two, coeff_product]

def edge (n b a : ℕ) : ℚ :=
  (n : ℚ)^2 * (((a : ℚ)*(n+b)*(n+b+1)*(n+b+2)/((n+a-1)*(b+1)))^2 -
    ((n : ℚ)+a+1)^2*(n+a)^2)

def boundary (n b d a t : ℕ) (H : ℕ → ℕ → ℚ) : ℚ :=
  -((t : ℚ)-a+1)*a^2*((n : ℚ)+t)^2*H a (t+1) +
    if b ≤ d then edge n b a else 0

private theorem raw_row (n k : ℕ) :
    ((n : ℚ)+1)^2 * raw (n+1) k = ((n : ℚ)+k+1)^2 * raw n k := by
  have h := Nat.choose_mul_succ_eq (n+k) k
  rw [show n+k+1-k=n+1 by omega, show n+k+1=n+1+k by omega] at h
  have hh : (((n+k).choose k : ℚ))*((n : ℚ)+k+1) =
      (((n+1+k).choose k : ℚ))*((n : ℚ)+1) := by exact_mod_cast (by simpa only [Nat.add_right_comm n 1 k] using h : (n+k).choose k*(n+k+1) = (n+1+k).choose k*(n+1))
  dsimp [raw]
  linear_combination -(((n+k).choose k : ℚ)*((n : ℚ)+k+1) +
    ((n+1+k).choose k : ℚ)*((n : ℚ)+1)) * hh

private theorem raw_mid (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℚ)^2 * raw n k = ((n : ℚ)+k)^2 * u n k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simpa [u, Nat.succ_eq_add_one, add_right_comm] using raw_row m k

private theorem raw_high (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℚ)^2*(n+1)^2 * raw (n+1) k =
      ((n : ℚ)+k)^2*((n : ℚ)+k+1)^2*u n k := by
  linear_combination (n : ℚ)^2 * raw_row n k + ((n : ℚ)+k+1)^2 * raw_mid n k hn

theorem conv_Icc (r b s c d : ℕ) : (conv r b s c d : ℚ) =
    ∑ i ∈ Icc (d-c) (min b d), raw r i * raw s (d-i) := by
  unfold conv
  push_cast
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    simp only [mem_Icc, le_min_iff] at hi
    exact mem_range.mpr (by omega)
  · intro i hi
    simp only [mem_sdiff, mem_range, mem_Icc, le_min_iff] at hi
    by_cases h : i ≤ b
    · have h' : ¬ d-i ≤ c := by omega
      simp [a, h']
    · simp [a, h]
  · intro i hi
    simp only [mem_Icc, le_min_iff] at hi
    have h : d-i ≤ c := by omega
    simp [raw, a, hi.2.1, h]

private theorem reflect (a b d : ℕ) (hab : a+b=d) (F : ℕ → ℕ → ℚ) :
    (∑ i ∈ Icc a b, F (d-i) i) = ∑ i ∈ Icc a b, F i (d-i) := by
  apply Finset.sum_nbij' (fun i ↦ d-i) (fun i ↦ d-i)
  all_goals simp only [mem_Icc]
  all_goals intros; first | omega | congr 1; omega

private def posTerm (n i j : ℕ) : ℚ := u n i * raw (n+1) j
private def midTerm (n i j : ℕ) : ℚ := raw n i * raw n j
private def scale (n : ℕ) : ℚ := 2*(n : ℚ)^4*(n+1)^2

private theorem shifted_sum (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ 2*n)
    (f : ℕ → ℚ) :
    (∑ i ∈ Icc (d-(n+1)) (min (n-1) d), f i) =
      (∑ i ∈ Icc (d-n) (min n d), f i) +
      (if n < d then f (d-n-1) else 0) - (if n ≤ d then f n else 0) := by
  by_cases h : n ≤ d
  · simp only [min_eq_left (by omega : n-1 ≤ d), min_eq_left h, if_pos h]
    have he := sum_Icc_succ_top (show d-n ≤ (n-1)+1 by omega) f
    rw [show n-1+1=n by omega] at he
    rw [he]
    by_cases h' : n < d
    · rw [if_pos h', ← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc]
      rw [sum_eq_sum_Ico_succ_bot (by omega : d-(n+1) < n-1+1)]
      rw [show d-(n+1)+1=d-n by omega, show d-(n+1)=d-n-1 by omega]
      ring
    · simp [h', show d-(n+1)=d-n by omega]
  · have h' : ¬ n < d := by omega
    simp [h,h',min_eq_right (by omega : d ≤ n-1),min_eq_right (by omega : d ≤ n),
      show d-(n+1)=d-n by omega]

private theorem scaled_pos (n i j : ℕ) (hn : 1 ≤ n) :
    scale n * posTerm n i j =
    2 * W n i j * (n : ℚ)^2 * ((n : ℚ)+j)^2 * ((n : ℚ)+j+1)^2 := by
  dsimp [scale,posTerm,W]
  linear_combination 2*(n : ℚ)^2*u n i * raw_high n j hn

private theorem scaled_mid (n i j : ℕ) (hn : 1 ≤ n) :
    scale n * midTerm n i j =
      2 * W n i j * ((n : ℚ)+1)^2 * ((n : ℚ)+i)^2 * ((n : ℚ)+j)^2 := by
  dsimp [scale,midTerm,W]
  linear_combination 2*((n : ℚ)+1)^2*(n : ℚ)^2*raw n j * raw_mid n i hn +
    2*((n : ℚ)+1)^2*((n : ℚ)+i)^2*u n i * raw_mid n j hn

private theorem scaled_extra (n b a : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    scale n * posTerm n (a-1) (b+1) =
      2*W n a b*(n : ℚ)^2*((a : ℚ)*(n+b)*(n+b+1)*(n+b+2)/((n+a-1)*(b+1)))^2 := by
  have h := u_step n (a-1) hn
  rw [show a-1+1=a by omega, Nat.cast_sub (by omega : 1 ≤ a)] at h
  push_cast at h
  have hs : ((n : ℚ)+a-1)^2*u n (a-1) = (a : ℚ)^2*u n a := by
    linear_combination -h
  have ht := u_step n b hn
  have hden : (((n : ℚ)+a-1)*(b+1)) ≠ 0 := by
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
    exact mul_ne_zero (by linarith) (by positivity)
  rw [scaled_pos _ _ _ hn]
  dsimp [W]
  push_cast
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hden)]
  linear_combination 2*(n : ℚ)^2*(n+b+1)^2*(n+b+2)^2*((b : ℚ)+1)^2*u n (b+1) * hs +
    2*(n : ℚ)^2*(n+b+1)^2*(n+b+2)^2*(a : ℚ)^2*u n a * ht

private theorem extra_identity (n b d : ℕ) (hn : 1 ≤ n) :
    scale n * ((if b < d then posTerm n (d-b-1) (d-(d-b-1)) else 0) -
      (if b ≤ d then posTerm n b (d-b) else 0)) =
    2*W n (d-b) (min b d)*(if b ≤ d then edge n b (d-b) else 0) := by
  by_cases h : b ≤ d
  · rw [if_pos h, if_pos h, min_eq_left h, mul_sub, scaled_pos _ _ _ hn]
    by_cases h' : b < d
    · rw [if_pos h', show d-(d-b-1)=b+1 by omega, scaled_extra _ _ _ hn (by omega)]
      dsimp [W,edge]; ring
    · rw [if_neg h', show d-b=0 by omega]
      simp [W,edge]
      ring
  · simp [h,show ¬b<d by omega]

private theorem sym_sum (n a b d : ℕ) (hn : 1 ≤ n) (hab : a+b=d) :
    (∑ i ∈ Icc a b, W n i (d-i) * Dsym n i (d-i)) =
    scale n * ((∑ i ∈ Icc a b, posTerm n i (d-i)) -
      ∑ i ∈ Icc a b, midTerm n i (d-i)) := by
  have h (i j : ℕ) : W n i j * Dsym n i j =
      (1/2 : ℚ) * (scale n * posTerm n i j + scale n * posTerm n j i) -
        scale n * midTerm n i j := by
    simp only [scaled_pos _ _ _ hn, scaled_mid _ _ _ hn, Dsym, W]
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [reflect a b d hab (posTerm n)]
  ring

theorem certificate_identity (n b d : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) (hd : d ≤ 2*b)
    (H : ℕ → ℕ → ℚ) (hs : ∀ i j, H i j = H j i) :
    2*(n : ℚ)^4*(n+1)^2*((D n b).coeff d : ℚ) =
      (∑ i ∈ Icc (d-b) (min b d), W n i (d-i)*(Dsym n i (d-i)+G n i (d-i) H)) +
      2*W n (d-b) (min b d)*boundary n b d (d-b) (min b d) H := by
  have hab : d-b+min b d=d := by omega
  have hle : d-b ≤ min b d := by omega
  change scale n * ((D n b).coeff d : ℚ) = _
  rw [coeff_D, Int.cast_sub, conv_Icc, conv_Icc]
  change scale n * ((∑ i ∈ Icc (d-(b+1)) (min (b-1) d), posTerm n i (d-i)) -
    ∑ i ∈ Icc (d-b) (min b d), midTerm n i (d-i)) = _
  rw [shifted_sum b d hb hd]
  simp_rw [mul_add (W _ _ _)]
  rw [sum_add_distrib, sym_sum n _ _ _ hn hab, sum_G n d _ _ hn hle hab H hs]
  have he := extra_identity n b d hn
  dsimp only [boundary]
  linear_combination he

#print axioms certificate_identity

end SunSquare.Shift

end

/-! ## The leading coefficient and the high-degree pairing -/

section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace SunSquare.Shift

private def bin (n k : ℕ) : ℤ := (n+k).choose k
private theorem bin_pos (n k : ℕ) : 0 < bin n k := by
  unfold bin
  exact_mod_cast Nat.choose_pos (show k ≤ n+k by omega)

private theorem row_step (n k : ℕ) : ((n:ℤ)+1)*bin (n+1) k = ((n:ℤ)+k+1)*bin n k := by
  have hh := Nat.choose_mul_succ_eq (n+k) k
  rw [show n+k+1-k=n+1 by omega,show n+k+1=n+1+k by omega] at hh
  unfold bin
  exact_mod_cast (by simpa [Nat.mul_comm, Nat.add_right_comm] using hh.symm :
    (n+1)*(n+1+k).choose k=(n+k+1)*(n+k).choose k)

private theorem col_step (n k : ℕ) : ((k:ℤ)+1)*bin n (k+1) = ((n:ℤ)+k+1)*bin n k := by
  have hh := Nat.succ_mul_choose_eq (n+k) k
  unfold bin
  exact_mod_cast (by simpa [Nat.mul_comm,Nat.add_assoc] using hh.symm :
    (k+1)*(n+(k+1)).choose (k+1)=(n+k+1)*(n+k).choose k)

private theorem bin_step (n k : ℕ) :
    ((n:ℤ)+1)*(k+1)*bin (n+1) (k+1) = ((n:ℤ)+k+1)*(n+k+2)*bin n k := by
  have hh := col_step (n+1) k
  push_cast at hh
  linear_combination ((n:ℤ)+1)*hh+((n:ℤ)+k+2)*row_step n k

private theorem bin_back (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((n:ℤ)+k)*((n:ℤ)+k-1)*bin (n-1) (k-1) = (n:ℤ)*k*bin n k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  linear_combination -bin_step u v

/-- The integral condition controlling the highest coefficient, in either order of n,k. -/
def stable (n k : ℕ) : Prop := 2*((n:ℤ)-k)^2 ≤ (n:ℤ)+k+1

theorem stable_iff (n b : ℕ) (hnb : n ≤ b) :
    stable n b ↔ (b-n)^2 ≤ (n+b+1)/2 := by
  unfold stable
  have hid : ((n:ℤ)-(b:ℤ))^2 = ((b-n:ℕ):ℤ)^2 := by rw [Nat.cast_sub hnb]; ring
  rw [hid]
  norm_cast
  omega

private theorem stable_above (n k b : ℕ) (hnk : n ≤ k) (hkb : k ≤ b)
    (hst : stable n b) : stable n k := by
  rcases hkb.eq_or_lt with hh | hh
  · rwa [hh]
  unfold stable at *
  have hi : (k:ℤ)+1 ≤ b := by exact_mod_cast hh
  have hn' : (n:ℤ) ≤ k := by exact_mod_cast hnk
  nlinarith [mul_nonneg (show 0 ≤ (b:ℤ)-k by omega)
    (show 0 ≤ 2*((b:ℤ)+k-2*n)-1 by omega)]

private theorem stable_range (n k b : ℕ) (hn : 1 ≤ n) (hkb : k ≤ b)
    (hsk : 2*n < k+b) (hst : stable n b) : stable n k := by
  by_cases hnk : n ≤ k
  · exact stable_above n k b hnk hkb hst
  have hp : n ≤ 2*n+1-k := by omega
  have hq : 2*n+1-k ≤ b := by omega
  have hh := stable_above n _ b hp hq hst
  unfold stable at *
  have he : ((2*n+1-k:ℕ):ℤ)=2*(n:ℤ)+1-k := by
    rw [Nat.cast_sub (by omega : k ≤ 2*n+1)]; push_cast; ring
  rw [he] at hh
  have hk' : (k:ℤ) ≤ n := by exact_mod_cast (show k≤n by omega)
  nlinarith

private theorem stable_limit (n b : ℕ) (hn : 1≤n) (hst : stable n b) : b ≤ 2*n := by
  by_contra! hx
  unfold stable at hst
  have hn' : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  have hb' : 2*(n:ℤ)+1 ≤ b := by exact_mod_cast hx
  nlinarith [mul_nonneg (show 0 ≤ (b:ℤ)-n by omega) (show 0 ≤ (b:ℤ)-n-2 by omega)]

private def leftBin (n k : ℕ) := bin (n-1) (k-1)
private def rightBin (n k : ℕ) := bin (n+1) (k+1)

private theorem sign_bin (n k : ℕ) (hn : 1≤n) (hk : 1≤k) :
    (bin n k)^2 ≤ leftBin n k * rightBin n k ↔ stable n k := by
  let s : ℤ := n+k
  let l : ℤ := s*(s-1)*((n:ℤ)+1)*(k+1)
  let r : ℤ := (n:ℤ)*k*(s+1)*(s+2)
  have hn' : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  have hk' : 1 ≤ (k:ℤ) := by exact_mod_cast hk
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hsp : 0 < s-1 := by omega
  have hs0 : 0 < s := by omega
  have hl : 0 < l := by unfold l; positivity
  have hb : 0 < bin n k ^2 := by have := bin_pos n k; positivity
  have hId : l*(leftBin n k*rightBin n k)=r*(bin n k)^2 := by
    dsimp only [l,r,s,leftBin,rightBin]
    linear_combination (((n:ℤ)+1)*(k+1)*bin (n+1) (k+1))*bin_back n k hn hk +
      ((n:ℤ)*k*bin n k)*bin_step n k
  have hEquiv : (bin n k)^2 ≤ leftBin n k * rightBin n k ↔ l ≤ r := by
    calc
      _ ↔ l * bin n k ^2 ≤ l*(leftBin n k*rightBin n k) := (mul_le_mul_iff_right₀ hl).symm
      _ ↔ _ := by rw [hId]; exact mul_le_mul_iff_left₀ hb
  rw [hEquiv]
  have hcoeff : 2*(r-l) = s*(s+2)-(2*s+1)*((n:ℤ)-k)^2 := by dsimp [l,r,s]; ring
  unfold stable
  change l ≤ r ↔ 2*((n:ℤ)-k)^2 ≤ s+1
  constructor
  · intro hh
    by_contra! hx
    have hprod := mul_nonneg (show 0 ≤ 2*s+1 by omega) (show 0 ≤ 2*((n:ℤ)-k)^2-(s+2) by omega)
    nlinarith
  · intro hh
    have hprod := mul_nonneg (show 0 ≤ 2*s+1 by omega) (show 0 ≤ s+1-2*((n:ℤ)-k)^2 by omega)
    nlinarith


private theorem convInt (r b s c d : ℕ) : conv r b s c d =
    ∑ i ∈ Icc (d-c) (min b d), bin r i ^2 * bin s (d-i) ^2 := by
  unfold conv
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    simp only [mem_Icc, le_min_iff] at hi
    exact mem_range.mpr (by omega)
  · intro i hi
    simp only [mem_sdiff, mem_range, mem_Icc, le_min_iff] at hi
    by_cases h : i ≤ b
    · have h' : ¬ d-i ≤ c := by omega
      simp [a, h']
    · simp [a, h]
  · intro i hi
    simp only [mem_Icc, le_min_iff] at hi
    have h : d-i ≤ c := by omega
    simp [bin, a, hi.2.1, h]

private theorem convTop (r b s c : ℕ) : conv r b s c (b+c) =
    bin r b ^2 * bin s c ^2 := by simp [convInt]

theorem top_stable (n b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    0 ≤ (D n b).coeff (2*b) ↔ stable n b := by
  rw [coeff_D,show 2*b=(b-1)+(b+1) by omega, convTop,
    show (b-1)+(b+1)=b+b by omega,convTop,sub_nonneg]
  have hp : 0 ≤ leftBin n b * rightBin n b :=
    mul_nonneg (bin_pos _ _).le (bin_pos _ _).le
  change bin n b ^2 * bin n b ^2 ≤ leftBin n b ^2 * rightBin n b ^2 ↔ _
  rw [←mul_pow (leftBin n b) (rightBin n b), ←sq, sq_le_sq₀ (sq_nonneg _) hp, sign_bin n b hn hb]

/-- The top coefficient gives the exact necessary bound for the order n ≤ b. -/
theorem top_iff (n b : ℕ) (hn : 1≤n) (hnb : n≤b) :
    0 ≤ (D n b).coeff (2*b) ↔ (b-n)^2 ≤ (n+b+1)/2 :=
  (top_stable n b hn (by omega)).trans (stable_iff n b hnb)

theorem top_counterexample (n b : ℕ) (hn : 1≤n) (hnb : n≤b)
    (hout : (n+b+1)/2 < (b-n)^2) : (D n b).coeff (2*b) < 0 :=
  lt_of_not_ge fun hh => (Nat.not_le_of_gt hout) ((top_iff n b hn hnb).mp hh)

theorem coeff_above_support (n b d : ℕ) (hb : 1≤b) (hd : 2*b<d) : (D n b).coeff d=0 := by
  rw [coeff_D,convInt,convInt]
  have h₁ : min (b-1) d < d-(b+1) := by omega
  have h₂ : min b d < d-b := by omega
  simp [Finset.Icc_eq_empty_of_lt h₁,Finset.Icc_eq_empty_of_lt h₂]

private def prodStep (n i j : ℕ) := leftBin n i * rightBin n j
private def prodMid (n i j : ℕ) := bin n i * bin n j

private theorem local_pair (n b i j : ℕ) (hn : 1≤n) (hi : 1≤ i) (hj : 1≤j)
    (hib : i≤b) (hjb : j≤b) (hd : 2*n< i+j) (hst : stable n b) :
    2*prodMid n i j ^2 ≤ prodStep n i j ^2 + prodStep n j i ^2 := by
  have h₁ := (sign_bin n i hn hi).mpr (stable_range n i b hn hib (by omega) hst)
  have h₂ := (sign_bin n j hn hj).mpr (stable_range n j b hn hjb (by omega) hst)
  have hm := mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg (bin_pos _ _).le (bin_pos _ _).le)
  have hdis := sq_nonneg (prodStep n i j-prodStep n j i)
  unfold prodStep prodMid at *
  nlinarith only [hm,hdis]

private theorem convShift (n b d : ℕ) (hbd : b<d) (hd : d≤2*b) :
    conv (n-1) (b-1) (n+1) (b+1) d =
      ∑ i ∈ Icc (d-b) b, prodStep n i (d-i)^2 := by
  rw [convInt,min_eq_left (by omega)]
  apply Finset.sum_nbij' (fun i => i+1) (fun i => i-1)
  · intro i hi
    simp only [mem_Icc] at *
    omega
  · intro i hi
    simp only [mem_Icc] at *
    omega
  · intro i _
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    dsimp [prodStep,leftBin,rightBin]
    rw [show d-(i+1)+1=d-i by omega]
    simp [mul_pow]

private theorem reflStep (n b d : ℕ) (hbd : b<d) (_hd : d≤2*b) :
    (∑ i ∈ Icc (d-b) b, prodStep n (d-i) i^2) =
      ∑ i ∈ Icc (d-b) b, prodStep n i (d-i)^2 := by
  apply Finset.sum_nbij' (fun i => d-i) (fun i => d-i)
  all_goals
    intro i hi
    simp only [mem_Icc] at *
    first | omega | rw [show d-(d-i)=i by omega]

/-- Above degree 2n all symmetric pairs on the truncated interval have a nonnegative sum. -/
theorem coeff_high_pair (n b d : ℕ) (hn : 1≤n) (hnb : n≤b)
    (hst : (b-n)^2 ≤ (n+b+1)/2) (hd : 2*n<d) : 0 ≤ (D n b).coeff d := by
  by_cases hdb : d≤2*b
  · have hs := (stable_iff n b hnb).mpr hst
    have hbd : b<d := lt_of_le_of_lt (stable_limit n b hn hs) hd
    have hp : (∑ i ∈ Icc (d-b) b, 2*prodMid n i (d-i)^2) ≤
        ∑ i ∈ Icc (d-b) b, (prodStep n i (d-i)^2 + prodStep n (d-i) i^2) := by
      apply sum_le_sum
      intro i hi
      simp only [mem_Icc] at hi
      exact local_pair n b i (d-i) hn (by omega) (by omega) hi.2 (by omega) (by omega) hs
    rw [←mul_sum,sum_add_distrib,reflStep n b d hbd hdb] at hp
    rw [coeff_D,convShift n b d hbd hdb,convInt,min_eq_left (by omega),sub_nonneg]
    simpa only [prodMid,mul_pow] using (show
      (∑ i ∈ Icc (d-b) b, prodMid n i (d-i)^2) ≤
      ∑ i ∈ Icc (d-b) b, prodStep n i (d-i)^2 by omega)
  · rw [coeff_above_support n b d (by omega) (by omega)]

#print axioms top_iff
#print axioms coeff_high_pair
#print axioms top_counterexample

end SunSquare.Shift

end

/-! ## The lower range and the minimum of the weights -/

section

open Finset
open scoped BigOperators
open SunSquare.WZ

namespace SunSquare.Shift

private theorem W_step_le (n i j : ℕ) (hn : 1 ≤ n) (hij : i ≤ j) :
    W n i (j+1) ≤ W n (i+1) j := by
  have hu (k : ℕ) : 0 ≤ u n k := by unfold u raw; positivity
  have hL : ((i : ℚ)+1)^2*((j : ℚ)+1)^2*W n i (j+1) =
      (((i : ℚ)+1)*(n+j : ℚ))^2*W n i j := by
    unfold W
    linear_combination (((i : ℚ)+1)^2*u n i) * u_step n j hn
  have hR : ((i : ℚ)+1)^2*((j : ℚ)+1)^2*W n (i+1) j =
      (((j : ℚ)+1)*(n+i : ℚ))^2*W n i j := by
    unfold W
    linear_combination (((j : ℚ)+1)^2*u n j) * u_step n i hn
  have hh : ((i : ℚ)+1)*(n+j : ℚ) ≤ ((j : ℚ)+1)*(n+i : ℚ) := by
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hij' : (i : ℚ) ≤ j := by exact_mod_cast hij
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hij')]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ ((i : ℚ)+1)*(n+j : ℚ)) hh 2
  have hw : 0 ≤ W n i j := mul_nonneg (hu _) (hu _)
  have hmul := mul_le_mul_of_nonneg_right hs hw
  rw [← hL, ← hR] at hmul
  exact le_of_mul_le_mul_left hmul (by positivity)

private theorem W_spread (n a k j : ℕ) (hn : 1 ≤ n) (hij : a+k ≤ j) :
    W n a (j+k) ≤ W n (a+k) j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (j+1) (by omega)
    rw [show j+1+k = j+(k+1) by omega] at h₁
    exact h₁.trans (W_step_le n (a+k) j hn (by omega))

theorem W_min (n a b i j : ℕ) (hn : 1 ≤ n) (hai : a ≤ i)
    (haj : a ≤ j) (hs : i+j = a+b) : W n a b ≤ W n i j := by
  rcases le_total i j with hij | hji
  · have h := W_spread n a (i-a) j hn (by omega)
    rwa [show j+(i-a) = b by omega, show a+(i-a) = i by omega] at h
  · have h := W_spread n a (j-a) i hn (by omega)
    rw [show i+(j-a) = b by omega, show a+(j-a) = j by omega] at h
    simpa only [W, mul_comm] using h

/-- Up to degree n, the original diagonal truncation supplies a lower bound. -/
theorem coeff_low_le (n b d : ℕ) (hbn : d < b) (hd : d ≤ n) :
    (SunSquare.D n).coeff d ≤ (D n b).coeff d := by
  rw [← D_diagonal, coeff_D, coeff_D]
  have hm : conv n b n b d = conv n n n n d := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp [a, show i ≤ b by omega, show d-i ≤ b by omega,
      show i ≤ n by omega, show d-i ≤ n by omega]
  rw [hm]
  apply sub_le_sub_right
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have h₁ : i ≤ b-1 := by omega
  have h₂ : d-i ≤ n+1 := by omega
  have h₃ : d-i ≤ b+1 := by omega
  by_cases h : i ≤ n-1
  · simp [a,h,h₁,h₂,h₃]
  · simp [a,h,h₁,h₂,h₃]
    positivity

/-- If d < b then none of the three shifted truncations incurs an endpoint correction. -/
theorem coeff_below_cutoff (n b d : ℕ) (hn : 1 ≤ n) (hdb : d < b) (hdn : d ≤ 2*n) :
    0 ≤ (D n b).coeff d := by
  by_cases hd : d ≤ n
  · exact (SunSquare.low n d hn hd).trans (coeff_low_le n b d hdb hd)
  let H : ℕ → ℕ → ℚ := fun _ _ => fluxScale n ((d:ℚ)/2)
  have he := certificate_identity n b d hn (by omega) (by omega) H (fun _ _ => rfl)
  have hbd : ¬ b ≤ d := by omega
  rw [show d-b=0 by omega, min_eq_right (by omega : d ≤ b)] at he
  have hb : boundary n b d 0 d H = 0 := by simp [boundary, hbd]
  rw [hb, mul_zero, add_zero] at he
  have hs : 0 ≤ ∑ i ∈ Icc 0 d, W n i (d-i)*(Dsym n i (d-i)+G n i (d-i) H) := by
    apply sum_nonneg
    intro i hi
    have hi' := (mem_Icc.mp hi).2
    have hj : (i:ℚ)+((d-i : ℕ):ℚ) = d := by exact_mod_cast (show i+(d-i)=d by omega)
    have hlocal := localQ_eq n i (d-i)
    rw [hj] at hlocal
    change 0 ≤ W n i (d-i)*(Dsym n i (d-i)+G n i (d-i) (fun _ _ => fluxScale n ((d:ℚ)/2)))
    rw [hlocal]
    have hn' : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
    have hd' : (n:ℚ) < d := by exact_mod_cast (show n < d by omega)
    have hd'' : (d:ℚ) ≤ 2*n := by exact_mod_cast hdn
    apply mul_nonneg _ (localQ_nonneg _ _ _ hn' (by linarith) (by linarith))
    unfold W u raw
    positivity
  rw [← he] at hs
  have hn' : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  exact_mod_cast nonneg_of_mul_nonneg_right hs (by positivity : 0 < 2*(n:ℚ)^4*(n+1)^2)

#print axioms coeff_below_cutoff
#print axioms W_min

end SunSquare.Shift

end

/-! ## Summation on the truncated interval -/

section

open Finset SunSquare.WZ

namespace SunSquare.Shift

/-- The correction bound is stated after multiplication by the positive midpoint.
This separates the finite telescoping argument from its rational polynomial certificate. -/
theorem middle_of_bound (n b a : ℕ) (hn : 1 ≤ n) (hnb : n < b) (hd : a+b ≤ 2*n)
    (bound : let h : ℚ := ((a:ℚ)+b)/2
             0 ≤ ((b:ℚ)-a+1) * quarticMean (quarticA n h) (quarticB n h) (quarticC n h) (b-a) +
               2*h * boundary n b (a+b) a b (fun _ _ => fluxScale n h)) :
    0 ≤ (D n b).coeff (a+b) := by
  let h : ℚ := ((a:ℚ)+b)/2
  let H : ℕ → ℕ → ℚ := fun _ _ => fluxScale n h
  have hn' : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hnb' : (n:ℚ) < b := by exact_mod_cast hnb
  have hd' : (a:ℚ)+b ≤ 2*n := by exact_mod_cast hd
  have hh : 0 < h := by dsimp [h]; linarith [Nat.cast_nonneg (α := ℚ) a]
  have hsum : h * (∑ i ∈ Icc a b, localQ n h ((i:ℚ)-h)) =
      ((b:ℚ)-a+1)*quarticMean (quarticA n h) (quarticB n h) (quarticC n h) (b-a) := by
    rw [mul_sum]
    simp_rw [localQ_expand _ _ _ hh]
    exact quartic_sum _ _ _ a b (by omega)
  have hbare : 0 ≤ (∑ i ∈ Icc a b, localQ n h ((i:ℚ)-h)) +
      2 * boundary n b (a+b) a b H := by
    apply nonneg_of_mul_nonneg_right _ hh
    rw [mul_add, hsum, ← mul_assoc, mul_comm h 2]
    exact bound
  have hloc (i : ℕ) (hi : i ≤ b) : Dsym n i (a+b-i) + G n i (a+b-i) H =
      localQ n h ((i:ℚ)-h) := by
    have he : (i:ℚ) + ((a+b-i:ℕ):ℚ) = (a:ℚ)+b := by
      exact_mod_cast (show i+(a+b-i)=a+b by omega)
    have hv := localQ_eq n i (a+b-i)
    rw [he, show ((i:ℚ)-((a+b-i:ℕ):ℚ))/2 = (i:ℚ)-((a:ℚ)+b)/2 by linarith] at hv
    exact hv
  have hw : 0 ≤ W n a b := by unfold W u raw; positivity
  have hwgt := mul_nonneg hw hbare
  rw [mul_add, mul_sum, ← mul_assoc (W n a b), mul_comm (W n a b) 2] at hwgt
  have he := certificate_identity n b (a+b) hn (by omega) (by omega) H (fun _ _ => rfl)
  rw [Nat.add_sub_cancel, min_eq_left (by omega : b ≤ a+b)] at he
  have hs : 0 ≤ 2*(n:ℚ)^4*(n+1)^2*((D n b).coeff (a+b) : ℚ) := by
    rw [he]
    refine hwgt.trans (add_le_add_right ?_ _)
    apply sum_le_sum
    intro i hi
    obtain ⟨hai,hib⟩ := mem_Icc.mp hi
    rw [hloc i hib]
    exact mul_le_mul_of_nonneg_right (W_min n a b i (a+b-i) hn hai (by omega) (by omega))
      (localQ_nonneg _ _ _ hn' (by dsimp [h]; linarith [Nat.cast_nonneg (α := ℚ) a])
        (by dsimp [h]; linarith))
  exact_mod_cast nonneg_of_mul_nonneg_right hs (by positivity : 0 < 2*(n:ℚ)^4*(n+1)^2)

theorem coeff_one_two_two : (D 1 2).coeff 2 = 11 := by
  norm_num [coeff_D, conv, a, sum_range_succ, Nat.choose]

#print axioms middle_of_bound
#print axioms coeff_one_two_two

end SunSquare.Shift

end

/-! ## Eight quadratic forms and the coefficientwise nonnegative remainder -/

section

namespace SunSquare.Shift

def upperMean (n b a : ℚ) : ℚ :=
  let h := (a+b)/2
  quarticMean (quarticA n h) (quarticB n h) (quarticC n h) (b-a)

def incoming (n b a : ℚ) : ℚ := a*(n+b)*(n+b+1)*(n+b+2)
def outgoing (n b a : ℚ) : ℚ := (n+a-1)*(b+1)*(n+a)*(n+a+1)

def edgeQuot (n b a : ℚ) : ℚ :=
  a^2*b+a^2+a*b^2+3*a*b*n+2*a*b+3*a*n+a-n^3+n

theorem edge_factor (n b a : ℚ) :
    incoming n b a - outgoing n b a = (b-a+1)*edgeQuot n b a := by
  unfold incoming outgoing edgeQuot
  ring

def cleared (n b a : ℚ) : ℚ :=
  30*((n+a-1)*(b+1))^2 *
    (upperMean n b a - 4*(n+1)*((a+b)/2+n)*a^2*(n+b)^2) +
    30*(a+b)*n^2*edgeQuot n b a*(incoming n b a + outgoing n b a)

/-- A quadratic form in x² and a. -/
def packet (L N H a x : ℚ) : ℚ := L*x^4 - N*a*x^2 + H*a^2

theorem packet_nonneg (L N H a x : ℚ) (hl : 0 < L) (hd : N^2 ≤ 4*L*H) :
    0 ≤ packet L N H a x := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*L)
  have he : 4*L*packet L N H a x = (2*L*x^2-N*a)^2+(4*L*H-N^2)*a^2 := by
    unfold packet
    ring
  rw [he]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))

def packets (a x y : ℚ) : ℚ :=
  a^7 * packet 48 800 3840 a x +
  a^6*x * packet 276 4584 26400 a x +
  a^6*y * packet 2592 1824 37440 a x +
  a^5*x^2 * packet 672 10492 70032 a x +
  a^5*x*y * packet 7236 12232 230448 a x +
  a^4*x^3 * packet 897 11674 91316 a x +
  a^4*x^2*y * packet 10878 10216 552944 a x +
  a^3*x^4 * packet 708 5269 61228 a x

theorem packets_nonneg (a x y : ℚ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ packets a x y := by
  unfold packets
  repeat' apply add_nonneg
  all_goals
    apply mul_nonneg (by positivity)
    apply packet_nonneg <;> norm_num

/- The 323 remaining monomials are grouped by powers of a, then x. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def remainderPoly (a x y : ℚ) : ℚ :=
  (
    (7920*y^2 + 56256*y^3 + 174720*y^4 + 312452*y^5 + 355980*y^6 + 269296*y^7 + 136100*y^8 + 44628*y^9 + 8680*y^10 + 768*y^11) +
    (15840*y + 149640*y^2 + 579840*y^3 + 1242034*y^4 + 1647568*y^5 + 1420972*y^6 + 805400*y^7 + 292202*y^8 + 62152*y^9 + 5952*y^10)*x +
    (7920 + 130512*y + 709920*y^2 + 1944752*y^3 + 3130883*y^4 + 3168072*y^5 + 2056750*y^6 + 839232*y^7 + 197826*y^8 + 20736*y^9)*x^2 +
    (37128 + 379200*y + 1496824*y^2 + 3122266*y^3 + 3863583*y^4 + 2957100*y^5 + 1386560*y^6 + 368416*y^7 + 42864*y^8)*x^3 +
    (74400 + 565268*y + 1720430*y^2 + 2779242*y^3 + 2614700*y^4 + 1450912*y^5 + 444342*y^6 + 58416*y^7)*x^4 +
    (83614 + 495634*y + 1177062*y^2 + 1453710*y^3 + 996104*y^4 + 362460*y^5 + 55116*y^6)*x^5 +
    (58175 + 271130*y + 495330*y^2 + 448066*y^3 + 202391*y^4 + 36744*y^5)*x^6 +
    (26123 + 94330*y + 127116*y^2 + 76328*y^3 + 17313*y^4)*x^7 +
    (7660 + 20590*y + 18588*y^2 + 5652*y^3)*x^8 +
    (1446 + 2636*y + 1218*y^2)*x^9 +
    (165 + 156*y)*x^10 +
    (9)*x^11
  ) +
  (
    (31680*y + 239664*y^2 + 795600*y^3 + 1523352*y^4 + 1861140*y^5 + 1513872*y^6 + 826560*y^7 + 294828*y^8 + 62880*y^9 + 6144*y^10) +
    (31680 + 402816*y + 1869000*y^2 + 4581692*y^3 + 6810138*y^4 + 6519476*y^5 + 4092660*y^6 + 1648964*y^7 + 391512*y^8 + 42048*y^9)*x +
    (163152 + 1426080*y + 5051248*y^2 + 9755098*y^3 + 11459058*y^4 + 8517680*y^5 + 3964700*y^6 + 1067316*y^7 + 127968*y^8)*x^2 +
    (352680 + 2411836*y + 6813986*y^2 + 10486250*y^3 + 9630420*y^4 + 5341184*y^5 + 1670376*y^6 + 228096*y^7)*x^3 +
    (418928 + 2309330*y + 5243442*y^2 + 6361980*y^3 + 4397060*y^4 + 1651732*y^5 + 263760*y^6)*x^4 +
    (301444 + 1348130*y + 2440260*y^2 + 2255664*y^3 + 1068290*y^4 + 206820*y^5)*x^5 +
    (137484 + 498100*y + 699652*y^2 + 450766*y^3 + 111414*y^4)*x^6 +
    (40980 + 118700*y + 119198*y^2 + 40734*y^3)*x^7 +
    (8272 + 17818*y + 9678*y^2)*x^8 +
    (1136 + 1350*y)*x^9 +
    (84)*x^10
  )*a +
  (
    (103680 + 789984*y + 2587500*y^2 + 4818280*y^3 + 5676528*y^4 + 4451648*y^5 + 2372572*y^6 + 849672*y^7 + 189464*y^8 + 20160*y^9) +
    (588672 + 3766800*y + 10291080*y^2 + 15832328*y^3 + 15232636*y^4 + 9596776*y^5 + 3969832*y^6 + 1006484*y^7 + 120144*y^8)*x +
    (1341960 + 7160464*y + 16146267*y^2 + 20286452*y^3 + 15728733*y^4 + 7748892*y^5 + 2293242*y^6 + 314304*y^7)*x^2 +
    (1616482 + 7094414*y + 13047593*y^2 + 13266922*y^3 + 8141081*y^4 + 2918540*y^5 + 473928*y^6)*x^3 +
    (1122257 + 4002314*y + 5993776*y^2 + 4921182*y^3 + 2258925*y^4 + 454164*y^5)*x^4 +
    (457407 + 1340350*y + 1679748*y^2 + 1080780*y^3 + 287013*y^4)*x^5 +
    (109197 + 288082*y + 308139*y^2 + 119688*y^3)*x^6 +
    (17159 + 46682*y + 31779*y^2)*x^7 +
    (2716 + 4878*y)*x^8 +
    (330)*x^9
  )*a^2 +
  (
    (500160 + 2897520*y + 7071220*y^2 + 9510516*y^3 + 7773476*y^4 + 4048932*y^5 + 1382592*y^6 + 305616*y^7 + 35136*y^8) +
    (2063040 + 9895760*y + 19564550*y^2 + 20825572*y^3 + 13213978*y^4 + 5294444*y^5 + 1353468*y^6 + 179232*y^7)*x +
    (3396320 + 13105060*y + 20319278*y^2 + 16645470*y^3 + 8130604*y^4 + 2493312*y^5 + 395040*y^6)*x^2 +
    (2840602 + 8471936*y + 9967438*y^2 + 6301858*y^3 + 2452450*y^4 + 491760*y^5)*x^3 +
    (1250514 + 2754450*y + 2510394*y^2 + 1365638*y^3 + 378468*y^4)*x^4 +
    (261396 + 444406*y + 413860*y^2 + 184554*y^3)*x^5 +
    (17578 + 56670*y + 55728*y^2)*x^6 +
    (1442 + 9534*y)*x^7
  )*a^3 +
  (
    (990000 + 4527984*y + 8390388*y^2 + 8108976*y^3 + 4420692*y^4 + 1414728*y^5 + 285744*y^6 + 35136*y^7) +
    (3169792 + 11542968*y + 16338004*y^2 + 11474964*y^3 + 4381120*y^4 + 1023792*y^5 + 150096*y^6)*x +
    (3890012 + 10674392*y + 10740483*y^2 + 5136580*y^3 + 1447780*y^4 + 271584*y^5)*x^2 +
    (2237322 + 4209406*y + 2742255*y^2 + 995500*y^3 + 270120*y^4)*x^3 +
    (558137 + 600650*y + 316065*y^2 + 159660*y^3)*x^4 +
    (24629 + 24722*y + 56133*y^2)*x^5
  )*a^4 +
  (
    (1050320 + 3700896*y + 4970620*y^2 + 3163380*y^3 + 979560*y^4 + 157344*y^5 + 20160*y^6) +
    (2578168 + 6791360*y + 6276230*y^2 + 2432660*y^3 + 438360*y^4 + 70080*y^5)*x +
    (2257800 + 3983732*y + 2107212*y^2 + 430272*y^3 + 100512*y^4)*x^2 +
    (790806 + 706152*y + 149678*y^2 + 76224*y^3)*x^3 +
    (32268*y^2)*x^4
  )*a^5 +
  (
    (649680 + 1663056*y + 1453360*y^2 + 483600*y^3 + 49760*y^4 + 6144*y^5) +
    (1160368 + 1982424*y + 937304*y^2 + 102464*y^3 + 16704*y^4)*x +
    (645412 + 51496*y^2 + 18048*y^3)*x^2 +
    (9696*y^2)*x^3
  )*a^6 +
  (
    (235440 + 390288*y + 169248*y^2 + 8448*y^3 + 768*y^4) +
    (273624 + 12192*y^2 + 1536*y^3)*x +
    (1152*y^2)*x^2 +
    (384*y)*x^3
  )*a^7 +
  (
    (46400 + 640*y^2) +
    (640*y)*x
  )*a^8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem remainder_nonneg (a x y : ℚ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ remainderPoly a x y := by
  unfold remainderPoly
  positivity

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
theorem cleared_identity (a x y : ℚ) :
    cleared (a+x+y+1) (a+x+2*y+2) a = packets a x y + remainderPoly a x y := by
  unfold cleared upperMean quarticMean quarticA quarticB quarticC edgeQuot incoming outgoing
    packets packet remainderPoly
  dsimp only
  ring

theorem cleared_nonneg (a x y : ℚ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ cleared (a+x+y+1) (a+x+2*y+2) a := by
  rw [cleared_identity]
  exact add_nonneg (packets_nonneg _ _ _ ha hx hy) (remainder_nonneg _ _ _ ha hx hy)

#print axioms cleared_nonneg
end SunSquare.Shift

end

/-! ## Clearing denominators and applying the polynomial certificate -/

section

namespace SunSquare.Shift

theorem cleared_eq (n b a : ℕ) (hn : 2 ≤ n) (hnb : n < b) :
    30*(((n:ℚ)+a-1)*(b+1))^2 *
      (((b:ℚ)-a+1)*upperMean n b a +
        2*(((a:ℚ)+b)/2)*boundary n b (a+b) a b (fun _ _ => fluxScale n (((a:ℚ)+b)/2))) =
    ((b:ℚ)-a+1)*cleared n b a := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hb' : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have ha' : (0:ℚ) ≤ a := by positivity
  have hden : (0:ℚ) < ((n:ℚ)+a-1)*(b+1) := mul_pos (by linarith) (by positivity)
  have he : (((n:ℚ)+a-1)*(b+1))^2*edge n b a =
      (n:ℚ)^2*((b:ℚ)-a+1)*edgeQuot n b a*(incoming n b a+outgoing n b a) := by
    have hh := edge_factor n b a
    rw [mul_assoc ((n:ℚ)^2) (_ - _ + 1) (edgeQuot _ _ _), ← hh]
    unfold edge incoming outgoing
    rw [div_pow, mul_left_comm, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hden))]
    ring
  have hf : (((a:ℚ)+b)/2)*fluxScale n (((a:ℚ)+b)/2) =
      2*((n:ℚ)+1)*(((a:ℚ)+b)/2+n) := by
    unfold fluxScale
    rw [mul_add, mul_div_cancel₀ _ (by positivity : ((a:ℚ)+b)/2 ≠ 0)]
    ring
  rw [boundary, if_pos (by omega : b ≤ a+b)]
  unfold cleared
  linear_combination 30*((a:ℚ)+b)*he -
    60*(((n:ℚ)+a-1)*(b+1))^2*((b:ℚ)-a+1)*a^2*((n:ℚ)+b)^2*hf

theorem middle_bound (n b a : ℕ) (hn : 2 ≤ n) (hnb : n < b) (hd : a+b ≤ 2*n) :
    0 ≤ ((b:ℚ)-a+1) * upperMean n b a + 2*(((a:ℚ)+b)/2) *
      boundary n b (a+b) a b (fun _ _ => fluxScale n (((a:ℚ)+b)/2)) := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hb' : (n:ℚ)+1 ≤ b := by exact_mod_cast hnb
  have hd' : (a:ℚ)+b ≤ 2*n := by exact_mod_cast hd
  have ha' : (0:ℚ) ≤ a := by positivity
  have hd₀ : (0:ℚ) < (n:ℚ)+a-1 := by linarith
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 30*(((n:ℚ)+a-1)*(b+1))^2)
  rw [cleared_eq n b a hn hnb]
  apply mul_nonneg (by linarith)
  have hp := cleared_nonneg a (2*n-(a:ℚ)-b) ((b:ℚ)-n-1) ha' (by linarith) (by linarith)
  convert hp using 2 <;> ring

#print axioms middle_bound
end SunSquare.Shift

end

/-! ## The sharp criterion for all nonnegative offsets -/

section

open scoped Polynomial

namespace SunSquare.Shift

/-- Below and including degree 2n, every outward shift works,
    even when its leading coefficient is negative. -/
theorem through_twice_row (n b : ℕ) (hn : 1 ≤ n) (hnb : n ≤ b)
    (d : ℕ) (hd : d ≤ 2*n) : 0 ≤ (D n b).coeff d := by
  rcases hnb.eq_or_lt with he | he
  · subst b
    exact SunSquare.sun_square n hn d
  by_cases hdb : d < b
  · exact coeff_below_cutoff n b d hn hdb hd
  by_cases hone : n = 1
  · subst n
    rw [show b = 2 by omega, show d = 2 by omega, coeff_one_two_two]
    norm_num
  obtain ⟨a,rfl⟩ : ∃ a, d = a+b := ⟨d-b,by omega⟩
  exact middle_of_bound n b a hn he hd (middle_bound n b a (by omega) he hd)

/-- The full coefficientwise inequality has precisely the same threshold
    as its top coefficient on every ray b = n + c with c ≥ 0. -/
theorem all_iff_top (n b : ℕ) (hn : 1 ≤ n) (hnb : n ≤ b) :
    (∀ d : ℕ, 0 ≤ (D n b).coeff d) ↔ 0 ≤ (D n b).coeff (2*b) := by
  refine ⟨fun h => h (2*b), ?_⟩
  intro ht d
  rcases le_or_gt d (2*n) with hd | hd
  · exact through_twice_row n b hn hnb d hd
  · exact coeff_high_pair n b d hn hnb ((top_iff n b hn hnb).mp ht) hd

/-- Cut off the rising-binomial square polynomial at row plus offset. -/
noncomputable def shifted (n c : ℕ) : ℤ[X] := P n (n+c)

theorem sharp_threshold (n c : ℕ) (hn : 1 ≤ n) :
    (∀ d : ℕ, 0 ≤ (shifted (n-1) c * shifted (n+1) c - shifted n c ^ 2).coeff d) ↔
      c^2 ≤ n + (c+1)/2 := by
  have he := (all_iff_top n (n+c) hn (by omega)).trans (top_iff n (n+c) hn (by omega))
  rw [show n+c-n=c by omega, show (n+(n+c)+1)/2=n+(c+1)/2 by omega] at he
  unfold shifted
  rw [show n-1+c=n+c-1 by omega, show n+1+c=n+c+1 by omega]
  exact he

/-- Consequently the only nonnegative offsets that work from the first row
    onward are zero and one. -/
theorem all_centers_iff (c : ℕ) :
    (∀ n : ℕ, 1 ≤ n → ∀ d : ℕ,
      0 ≤ (shifted (n-1) c * shifted (n+1) c - shifted n c ^ 2).coeff d) ↔ c ≤ 1 := by
  constructor
  · intro H
    have h := (sharp_threshold 1 c le_rfl).mp (H 1 le_rfl)
    by_contra! hc
    have hc' : 2*c ≤ c^2 := by nlinarith
    omega
  · intro hc n hn
    apply (sharp_threshold n c hn).mpr
    interval_cases c <;> simp

#print P
#print D
#print shifted
#check all_iff_top
#check sharp_threshold
#print axioms through_twice_row
#print axioms all_iff_top
#print axioms sharp_threshold
#print axioms all_centers_iff

end SunSquare.Shift

end
