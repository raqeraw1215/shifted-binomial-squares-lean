# 内移截断的系数对数凸性

对整数 $n,b\ge1$，记

$$
F_{n,b}(q)=\sum_{k=0}^b\binom{n+k}{k}^2q^k,\qquad
D_{n,b}=F_{n-1,b-1}F_{n+1,b+1}-F_{n,b}^2,\qquad
C_d=[q^d]D_{n,b}.
$$

以下固定正整数 $c=n-b$。把保证所有更大或相等的截断下标均满足系数非负性的最小正整数记为

$$
\beta(c)=\min\{B\ge1:\ \forall b\ge B,\ \forall d\ge0,\ [q^d]D_{b+c,b}\ge0\}.
$$

我们将证明这个最小值存在，且

$$
c^2+\lceil c/2\rceil\le\beta(c)\le128c^2\quad(c\ge1),\qquad
29c^2<\beta(c)\le128c^2\quad(c\ge150).
$$

次高次系数的变号点恰为 $b=c^2+\lceil c/2\rceil$。对于所有 $c\ge150$，行 $b=29c^2$ 在次数 $2b-13c$ 处有负系数，而最高的 $4c+1$ 个系数均非负。因此，无论事先指定检查两端各多少个系数，总有通过这些检查却含负系数的内移行。

## 次高次系数的精确符号

令 $s=n+b$，$B_b=\binom{s}{b}$。一行的次高次系数与最高次系数之比是 $(b/s)^2$。乘积的缺次为一时，恰有一个因子贡献次高次项。两行最高项的阶乘比给出

$$
\frac{C_{2b-1}}{B_b^4}
=\left(\frac{nb(s+1)(s+2)}{s(s-1)(n+1)(b+1)}\right)^2
\left[\left(\frac{b-1}{s-2}\right)^2+
      \left(\frac{b+1}{s+2}\right)^2\right]
-2\left(\frac b s\right)^2 .
$$

当 $b=1$ 时，方括号中第一项为零，正好处理 $F_{n-1,0}$ 这个常数因子。令 $L=(b+1)s(n+1)(s-1)(s-2)>0$。由 $(b\pm1)(s\mp2)=bs-2\pm c$，有 $L^2C_{2b-1}/B_b^4=2b^2P(b,c)$，其中

$$
P(b,c)=n^2(s+1)^2\big((bs-2)^2+c^2\big)
       -\big((b+1)(n+1)(s-1)(s-2)\big)^2 .
$$

代入 $n=b+c$ 后，$P$ 关于 $b$ 的次数为六。记 $H(u,c,t)=\sum_{j=0}^6 [b^j]P(b,c)\,u^jt^{6-j}$。

若 $b\ge c^2+\lceil c/2\rceil$ 且 $c\ge2$，作代换 $c=x+2$，$b=c^2+c/2+y$。所得 $x,y$ 非负，展开 $P$ 得到 47 个正系数，常数项为 $12008$。对于 $c=1$，展开 $P(2+y,1)$ 得到 7 个正系数，常数项为 $324$。

若 $b<c^2+\lceil c/2\rceil$，由整性有 $b\le T=c^2+(c-1)/2$。令 $x=c-1$，$y=b-1$，$z=T-b$。将 $T=(x+1)^2+x/2$ 代入下式，得到的 65 个非零系数均为正。

$$
-H(z+Ty,x+1,y+z)-16(y+z)^6 .
$$

由于 $z+Ty=b(y+z)$，齐次性给出 $(y+z)^6(-P(b,c)-16)\ge0$。若 $y+z=T-1>0$，则 $P(b,c)\le-16$。其余只有 $c=b=1$，直接算得 $P(1,1)=-16$。这就证明了次高次系数两侧的严格符号。上述三个展开均可直接由显示的 $P,H$ 在有理多项式环内复算。

## 截断恒等式与四次式

先处理 $d<b$。常数系数为零。当 $1\le d<b\le n$ 时，两组卷积的指标均为 $0\le i\le d$。置 $j=d-i$，$\delta=i-j$，$X=n+i$，$Y=n+j$，并记

$$
u_i=\binom{n-1+i}{i}^2,\quad W_{ij}=u_i u_j,\quad S=n^4(n+1)^2,
$$

$$
T_{ij}=n^2\big[X^2(X+1)^2+Y^2(Y+1)^2\big]-2(n+1)^2X^2Y^2,\qquad
G_{ij}=X^2j^2(\delta+1)-i^2Y^2(\delta-1).
$$

将卷积反射后相加，得 $2SC_d=\sum W_{ij}T_{ij}$。递推式 $(i+1)^2u_{i+1}=(n+i)^2u_i$ 使 $\sum W_{ij}G_{ij}$ 的相邻项相消，在这个完整区间和为零。取 $\ell=2nd+d+4n^2+4n$，则

$$
4(dT_{ij}+\ell G_{ij})=
2n(d+2n)\big((n-d)(d+2n)+2n-d\big)\delta^2
+2n(2dn+d+4n^2+5n+1)\delta^4\ge0 .
$$

这证明了全部 $d<b$ 的系数非负。次数 $d>2b$ 的系数均为零。

以下设 $b\le d\le2b$，置 $a=d-b$，$r=b-a$，$h=d/2$，$z=i-h$。此时 $n=b+c\ge2$，$0<h\le n$。令 $\lambda=2(n+1)(n+h)/h$，$Q(z)=T_{ij}+\lambda G_{ij}$。对截断区间 $a\le i\le b$ 作同样的求和，得到

$$
2SC_d=\sum_{i=a}^b W_{ij}Q(i-h)
 +2W_{ab}\big[E-\lambda(r+1)a^2(n+b)^2\big],                       \tag{1}
$$

$$
E=n^2\left[
\left(\frac{a(n+b)(n+b+1)(n+b+2)}{(n+a-1)(b+1)}\right)^2
-(n+a+1)^2(n+a)^2\right].
$$

当 $a>0$ 时，外乘积的真实求和区间删除了 $(b,a)$，并加入 $(a-1,b+1)$，两项之差给出 $E$。当 $a=0$ 时只有删除项，此式恰给出 $E=-S$。截断区间两端未相消的 $G_{ij}$ 之和为 $2W_{ab}(r+1)a^2(n+b)^2$。这些端点贡献在式 (1) 中保留了符号。

写 $f(z)=hQ(z)=Az^4+Bz^2+C$。直接展开得

$$
\begin{aligned}
 A&=2(8hn^2+8hn+h+8n^3+10n^2+2n),\\
 B&=-2(8h^3n+2h^3+10h^2n^2+4h^2n-hn^2-2n^4-2n^3),\\
 C&=2h^3(h+n)^2 .
\end{aligned}
$$

下面将用到整个 $0<h\le n$ 上的 $f\ge0$。显然 $A,C>0$。若 $n\le2h$，则

$$
4AC-B^2=4n^2(2n^2+2n-2h^2+h)J,
$$

$$
J=16h^4+32h^3n+10h^2n^2+4h^3+(4h^2-n^2)(2n^2+2n+h)\ge0 .
$$

若 $3h\le n$，代 $n=3h+u$ 后，
$B=96h^4+98h^3+4u^4+(48h+4)u^3+(196h^2+38h)u^2+(296h^3+112h^2)u\ge0$。
在剩余的 $2h<n<3h$ 内，取 $u=3h-n$，$v=n-h$，其中 $v>n/2\ge1$。相同的 $J$ 满足

$$
16J=64u^4+(376v+26)u^3+(768v^2+78v)u^2
       +(600v^3+22v^2)u+v^3(112v-62)\ge0.
$$

凡用到 $4AC-B^2\ge0$ 时，恒等式 $4Af(z)=(2Az^2+B)^2+4AC-B^2$ 给出结论。

## 每一行所有系数的统一充分界

用 $\langle g\rangle_r=(r+1)^{-1}\sum_{k=0}^r g(k-r/2)$ 表示中心格点上的平均，记 $p=r^2/4-z^2=(i-a)(j-a)$。由中心幂和公式，

$$
M=\langle f\rangle_r =
 A\frac{r(r+2)(3r^2+6r-4)}{240}+B\frac{r(r+2)}{12}+C,
$$

$$
M_1=\langle pf\rangle_r =
 A\frac{r(r-2)(r-1)(r+2)(3r^2-20)}{3360}
 +B\frac{r(r-2)(r-1)(r+2)}{120}
 +C\frac{r(r-1)}6 .
$$

中间权重满足 $W_{ij}\ge W_{ab}(1+p/(n+2))$。证明时只需考虑从 $(a,b)$ 向中心移动。一步 $(i,j+1)\mapsto(i+1,j)$ 的权重比为

$$
\left(1+\frac{(n-1)(j-i)}{(i+1)(n+j)}\right)^2
 \ge 1+\frac{n-1}{n^2}(j-i),
$$

因为 $i\le j$、$i+1\le n$、$j\le n$。连续向内走 $k$ 步时，非负增量中的间距之和为 $\sum_{\ell=0}^{k-1}(r-1-2\ell)=k(r-k)=p$。将乘积中的一次项保留，并使用 $(n-1)/n^2\ge1/(n+2)$，即得所需下界。另一半区间由对称性给出。

记

$$
U=(r+1)M+2h\big[E-\lambda(r+1)a^2(n+b)^2\big].
$$

由 (1) 和 $f\ge0$ 得

$$
2hSC_d\ge W_{ab}\left(U+\frac{r+1}{n+2}M_1\right).                 \tag{2}
$$

为消去 $E$ 的分母，置 $D_0=(n+a-1)(b+1)$，$I=a(n+b)(n+b+1)(n+b+2)$，$O=D_0(n+a)(n+a+1)$，$K=a(b+1)(a+b+3n+1)-n^3+n$。由于 $I-O=(r+1)K$，得到如下多项式。

$$
\mathcal P=\frac{30D_0^2 U}{r+1}
=30D_0^2\big[M-4(n+1)(h+n)a^2(n+b)^2\big]
  +30(a+b)n^2 K(I+O).
$$

代入 $b=a+r$、$n=b+c$。将式 (2) 右边除以 $W_{ab}$，再乘以正数 $112(n+2)\cdot30D_0^2/(r+1)$，得到等式 (3) 的左边。

$$
\begin{aligned}
112\big[(n+2)\mathcal P+30D_0^2M_1\big]
={}&(b-128c^2)G_0+(r-30c)^2G_1\\
 &+(b-128c)G_2+(b-128)G_3+G_4+\mathcal S.                       \tag{3}
\end{aligned}
$$

$G_0,G_4$ 是 $a,r,c$ 的非负系数多项式，$G_1,G_2,G_3$ 是 $a,r$ 的非负系数多项式。它们依次对应 Lean 中的 **inwardGap**、**inwardSquare**、**inwardLinear**、**inwardBase**、**inwardRest**。五张表分别有 135、9、19、31、351 个非零系数，最小值依次为 1、3787、7、1、1。$\mathcal S$ 是七个六次式分别乘以 $a^{7-j}r^j$ 后的和，$0\le j\le6$。每行对应的六次式均可分解为平方项与二次型之和。

$$
\begin{aligned}
Lr^6+Mar^4-Na^2r^2+Ha^3
={}&L(r^2-ta)^2(r^2+2ta)\\
 &+a\big[Mr^4-(N-3t^2 L)ar^2+(H-2t^3L)a^2\big].
\end{aligned}
$$

| $j$ | $L$ | $M$ | $N$ | $H$ | $t$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 384 | 1254 | 78848 | 376320 | 7 |
| 1 | 2208 | 12601 | 590912 | 2811970 | $15/2$ |
| 2 | 5376 | 48106 | 1837261 | 8874115 | 8 |
| 3 | 7176 | 96552 | 3116575 | 15177267 | 8 |
| 4 | 5664 | 113286 | 3104538 | 14778598 | 8 |
| 5 | 2640 | 82371 | 1746500 | 7367799 | 8 |
| 6 | 672 | 37153 | 280548 | 499800 | 3 |

逐行有 $(N-3t^2L)^2\le4M(H-2t^3L)$，故方括号内的二次型非负。[英文补充稿第 5 节](paper/inward.pdf#page=5) 给出了构造这些非负系数多项式的消元算法。复算式 (3) 可用随附的 [check_inward.py](check_inward.py)。形式化的等式为 [ShiftedSquares.lean](ShiftedSquares.lean) 中的 **inward_identity**。两边在 $\mathbb Q[a,r,c]$ 内恒等。当 $c\ge1$ 且 $b\ge128c^2$ 时，式 (3) 右边各项均非负。由 (2) 得 $C_d\ge0$。结合低次系数及支集外系数，这就证明了统一上界。

## 在 $b=29c^2$ 构造负系数

设 $c\ge150$，取 $b=29c^2$，$n=b+c$，$r=13c$，$a=b-r$，$d=a+b=58c^2-13c$。这次需要式 (1) 中权重的上界。令 $t=b-24c>0$，$A_0=(a+1)(n+a)$，则

$$
r^2\le6t,\qquad t(n-1)\big(2A_0+r(n-1)\big)\le A_0^2.             \tag{4}
$$

第一式化为 $5c^2\ge144c$。第二式的右边减左边在 $x=c-150$ 中为七次多项式，八个系数均为正。

对一步 $(i,j+1)\mapsto(i+1,j)$，写 $g=j-i$、$V=(i+1)(n+j)\ge A_0$，其中 $0\le g\le r$。由 (4) 知 $A_0\ge2t(n-1)$，又 $V^2-2t(n-1)V$ 在 $V\ge A_0$ 上递增。因此
$t(n-1)(2V+g(n-1))\le V^2$。权重比 $(1+(n-1)g/V)^2$ 至多为 $1+g/t$。

取 $J_5(x)=1+x+x^2/2+x^3/6+x^4/24+x^5/84$。当 $0\le x\le3/2$、$y\ge0$ 时，$J_5(x+y)\ge(1+y)J_5(x)$。事实上，两边相减后，$y$ 的一次项为 $yx^4(3/2-x)/84$，高次项的系数非负。向内逐步相乘，已走步的间距总和除以 $t$ 等于当前的 $p/t\le r^2/(4t)\le3/2$。于是对所有格点有

$$
W_{ij}\le W_{ab}J_5(p/t).
$$

定义

$$
g_t(p)=t^4p+t^3p^2/2+t^2p^3/6+tp^4/24+p^5/84,\qquad
M_5=\langle g_t(r^2/4-z^2)\, f(z)\rangle_r .
$$

因 $J_5(p/t)=1+g_t(p)/t^5$，从 (1)、$f\ge0$ 及权重上界得

$$
2hSC_d\le W_{ab}\left(U+\frac{r+1}{t^5}M_5\right).
$$

乘以正常数 $30D_0^2t^5/(r+1)$ 后，括号中的量成为 $N=t^5\mathcal P+30D_0^2M_5$。这里的 $M_5$ 只用到最高十四阶的偶矩。具体可将 $g_t(r^2/4-z^2)f(z)$ 展开，再对 $0\le j\le7$ 作替换

$$
z^{2j}\longmapsto
\frac{B_{2j+1}(1+r/2)-B_{2j+1}(-r/2)}{(2j+1)(r+1)} ,
$$

其中 $B_m$ 为伯努利多项式。这一公式由
$B_m(x+1)-B_m(x)=m x^{m-1}$ 逐项相消得到，也适用于半整数格点。在给定的 $n,b,a,t$ 下，$-N$ 关于 $x=c-150$ 的次数为 28，从常数项到最高次项的 29 个系数全部为正。式 (4) 及这里的符号检验均只须将给出的多项式展开一次，细节见 [check_inward.py](check_inward.py) 中的系数检查及 [ShiftedSquares.lean](ShiftedSquares.lean) 的 **ratio_certificate**、**neg_cert**。于是 $N<0$。因 $W_{ab}>0$，得到 $C_{58c^2-13c}<0$。

## 最后一次出现负系数的位置与两端检测

统一上界保证了 $\beta(c)$ 定义中的集合非空。次高次系数的严格符号给出 $\beta(c)\ge c^2+\lceil c/2\rceil$，而 $b=29c^2$ 的负系数对 $c\ge150$ 给出 $\beta(c)>29c^2$。又因 $\beta(c)\ge2$，行 $b=\beta(c)-1$ 必有一个负系数，否则这行及以后的每行所有系数都非负，与 $\beta(c)$ 的最小性矛盾。因此 $\beta(c)-1$ 正是出现负系数的最后一行。

最后证明同一反例族的高端系数均可通过一个随 $c$ 增长的窗口。一般地，若整数 $0\le s<b$ 且

$$
2(c+s)^2\le2b+c+1-s,                                                \tag{5}
$$

则 $C_{2b-s}\ge0$。为此记 $B_i=\binom{n+i}{i}$、$L_i=\binom{n+i-2}{i-1}$、$R_i=\binom{n+i+2}{i+1}$。直接比较阶乘比可得对于 $i\ge1$，

$$
L_iR_i\ge B_i^2\quad\Longleftrightarrow\quad 2(n-i)^2\le n+i+1 .
$$

确实，令 $u=n+i$，两边比值的分子与分母之差的两倍为 $u(u+2)-(2u+1)(n-i)^2$，而 $u(u+2)/(2u+1)$ 严格介于 $(u+1)/2$ 与 $(u+2)/2$ 之间。取 $d=2b-s$，把外乘积的第一个指标从 $i-1$ 改为 $i$，与反射项相加，得

$$
2C_d=\sum_{i=b-s}^b
\big((L_iR_j)^2+(L_jR_i)^2-2B_i^2B_j^2\big),\qquad j=d-i .
$$

两个指标均落在 $[b-s,b]$ 内。式 (5) 保证整个区间内 $2(n-i)^2\le n+i+1$。于是
$(L_iR_j)(L_jR_i)\ge B_i^2B_j^2$，再用两数平方和至少为乘积的两倍，即知每一项非负。

取 $b=29c^2$、$c\ge150$，则对 $0\le s\le4c$ 有 $2(c+s)^2+s\le50c^2+4c\le58c^2+c+1$，故式 (5) 成立。给定任意 $k\ge0$，取 $c=k+150$。所有 $0\le i\le k$ 的低次系数 $C_i$ 由 $i<b$ 非负，高次系数 $C_{2b-i}$ 由上面的窗口估计非负。与此同时，$d=58c^2-13c$ 满足 $k<d$ 且 $d+k<2b$，而 $C_d<0$。这就证明了 **no_fixed_window** 的全部量词。

## 说明与文献

本文的 $\beta(c)$ 对应[英文补充稿](paper/inward.pdf)中的 $T(c)$ 和 Lean 文件中的 **onset**。这里没有假设非负性在第一次成立后一直保持，也没有确定最优常数。

- [孙智伟的猜想 1.1(i)](https://arxiv.org/html/2505.02767v4) 对应 $b=n$ 的原始问题。此前公开的平方情形证明包括 [2026 年 11 月的 Zenodo 记录](https://doi.org/10.5281/zenodo.24438493) 和 [12 月的研究笔记](https://github.com/FlareZ123/sniper/blob/fc8a2e2fea6da42e9cae130deee86bcefad2a650/problems/sun-binomial-q-log-convexity/im-results/r2-complete-agent22.md)。
- [Su 与 Wang 的命题 2](https://arxiv.org/pdf/0809.1579#page=8) 给出了帕斯卡三角形相应射线的标量转折点。这个结果涉及最高次项。
- [配套预印本](paper/main.pdf) 给出了向外截断的精确判据和本文使用的求和恒等式。

OpenAI Codex 在本项目中完成了内移推广的探索、证明构造、Lean 形式化、符号核验、文献检索与补充稿起草。本文尚未经过同行评审。
