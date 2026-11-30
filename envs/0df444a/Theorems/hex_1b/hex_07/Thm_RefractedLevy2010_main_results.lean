-- Prove2me | Theorems.hex_1b.hex_07.Thm_RefractedLevy2010_main_results
-- name    : RefractedLevy2010.main_results
-- status  : Open
-- author  : @WillR
-- created : 2026-11-30T13:07:55.536159+00:00
-- url     : https://prove2.me/theorems/1b073395-12f8-509c-9520-0e7a36ea9d5c
-- title:
--   Complete mathematical results of Kyprianou and Loeffen (2010)
-- statement:
--   The following independently quantified assertions hold.
--
--   **Theorem 1: strong existence and pathwise uniqueness.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For every real initial reserve $x$ and threshold $b$, there exists an adapted jointly measurable process $U$ with càdlàg paths satisfying
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds
--   $$
--
--    for all $t\ge0$ simultaneously almost surely. Every other such solution is indistinguishable from $U$.
--
--   **Scale-function existence for the original and perturbed exponents.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $q\ge0$. There exist scale functions $W,V$ and greatest nonnegative roots $p,r$ for the respective exponents $\psi(\theta)$ and $\psi(\theta)-\delta\theta$ at discount $q$. Both scale functions vanish below zero, are nonnegative, continuous and nondecreasing on $[0,\infty)$ and have Laplace transforms $(\psi(\theta)-q)^{-1}$ and $(\psi(\theta)-\delta\theta-q)^{-1}$ above their respective roots. When $q>0$, $0<p<r$.
--
--   **Theorem 4: two-sided exit identities.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $Z_W(x)=1+q\int_0^xW(y)\,dy$ and $z(x)=Z_W(x)+\delta q\int_b^x V(x-y)W(y)\,dy$. If $a>0$ and $0\le x,b\le a$, then
--
--   $$
--   \mathbb E[e^{-qT_a^+};T_a^+<T_0^-]=\frac{w(x,0)}{w(a,0)},
--   $$
--
--
--
--   $$
--   \mathbb E[e^{-qT_0^-};T_0^-<T_a^+]=z(x)-\frac{z(a)}{w(a,0)}w(x,0).
--   $$
--
--
--
--   **Theorem 5(i): one-sided upper exit.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $p=\Phi(q)$ for the greatest nonnegative root of $\psi(\theta)=q$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define $h(x)=e^{px}+\delta p\int_b^x e^{pz}V(x-z)\,dz$. If $x,b\le a$, then $\mathbb E[e^{-qT_a^+};T_a^+<\infty]=h(x)/h(a)$.
--
--   **Theorem 5(ii): discounted ruin transform.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $r=\varphi(q)$ for the greatest nonnegative root of $\psi(\theta)-\delta\theta=q$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $Z_W(x)=1+q\int_0^xW(y)\,dy$ and $z(x)=Z_W(x)+\delta q\int_b^x V(x-y)W(y)\,dy$. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. For $x,b\ge0$,
--
--   $$
--   \mathbb E[e^{-qT_0^-};T_0^-<\infty]=z(x)-q\frac{L_r(W)}{L_r(W')}w(x,0).
--   $$
--
--
--
--   **Theorem 5(ii): undiscounted ruin probability.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $W,V$ be the zero-scale functions for the original and shifted exponents. Assume $X_1$ is integrable with $m=\mathbb E X_1>\delta$ and $x,b\ge0$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Then
--
--   $$
--   P(T_0^-<\infty)=1-\frac{m-\delta}{1-\delta W(b)}w(x,0).
--   $$
--
--
--
--   **Theorem 6(i): two-sided killed resolvent.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For $a>0$ and $0\le x,b\le a$, the density of the resolvent killed at $T_0^-\wedge T_a^+$ is zero outside $[0,a]$ and on $[0,a]$ equals
--
--   $$
--   \frac{w(x,0)}{w(a,0)}k(a,y)-k(x,y).
--   $$
--
--
--
--   **Theorem 6(ii): lower-killed resolvent.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $r=\varphi(q)$ for the greatest nonnegative root of $\psi(\theta)-\delta\theta=q$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For $x,b\ge0$ the density of the resolvent killed at $T_0^-$ is zero for $y<0$ and otherwise is
--
--   $$
--   \frac{w(x,0)}{L_r(W')}C(y)-k(x,y),
--   $$
--
--    where $C(y)=e^{-ry}/\delta$ for $y\ge b$ and $C(y)=L_r(z\mapsto W'(z-y))$ for $y<b$.
--
--   **Theorem 6(iii): upper-killed resolvent.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $p=\Phi(q)$ for the greatest nonnegative root of $\psi(\theta)=q$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $h(x)=e^{px}+\delta p\int_b^x e^{pz}V(x-z)\,dz$. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For $x,b\le a$ the density of the resolvent killed at $T_a^+$ is zero for $y>a$ and otherwise equals $h(x)k(a,y)/h(a)-k(x,y)$.
--
--   **Theorem 6(iv): full resolvent.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $p=\Phi(q)$ and $r=\varphi(q)$ for the greatest nonnegative roots of $\psi(\theta)=q$ and $\psi(\theta)-\delta\theta=q$. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $h(x)=e^{px}+\delta p\int_b^x e^{pz}V(x-z)\,dz$. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For all real $x,b$, the full resolvent (killing time infinity) has density
--
--   $$
--   e^{-pb}h(x)\frac{r-p}{p}C(y)-k(x,y),
--   $$
--
--    where $C(y)=e^{-r(y-b)}/\delta$ for $y\ge b$ and $C(y)=e^{rb}L_r(z\mapsto W'(z-y))$ for $y<b$.
--
--   **Theorem 7: discounted downward creeping with initial-ruin boundary.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $r=\varphi(q)$ for the greatest nonnegative root of $\psi(\theta)-\delta\theta=q$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. For $x,b\ge0$, the discounted expectation of ruin at zero is one if $x=0$ and $X$ has unbounded variation, since ruin is immediate; otherwise it is zero when $\sigma=0$. In the remaining case it equals
--
--   $$
--   \frac{\sigma^2}{2}\left(W'(x)+\delta\int_b^xV(x-z)W''(z)\,dz-\frac{L_r(W'')}{L_r(W')}w(x,0)\right),
--   $$
--
--    with the right derivative used at zero.
--
--   **Lemma 12: uniform strong approximation of refracted paths.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $X_n$ be a sequence of bounded-variation spectrally negative Lévy processes on the same probability space (with their own filtrations), each satisfying the drift constraint for $\delta$, converging almost surely uniformly on each compact time interval to $X$; if $X$ has unbounded variation their bounded-variation drifts tend to infinity. For the same initial reserve $x$ and threshold $b$, let $U_n$ be their strong solutions. There exists a jointly measurable càdlàg process $U$ such that for every finite $T\ge0$, $\sup_{0\le t\le T}|U_n(t)-U(t)|\to0$ almost surely.
--
--   **Proposition 15: identification of an atom-free strong limit.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $X_n$ be a sequence of bounded-variation spectrally negative Lévy processes on the same probability space (with their own filtrations), each satisfying the drift constraint for $\delta$, converging almost surely uniformly on each compact time interval to $X$; if $X$ has unbounded variation their bounded-variation drifts tend to infinity. For the same initial reserve $x$ and threshold $b$, let $U_n$ be their strong solutions. Let $U$ be a jointly measurable càdlàg process to which $U_n$ converges almost surely uniformly on each compact time interval. If $P(U_t=b)=0$ for Lebesgue-almost every $t>0$, then $U$ is an adapted strong solution of the refraction equation for $X$, and every other such solution is indistinguishable from it.
--
--   **Theorem 16: bounded-variation scale convolution identity.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Assume $X$ has bounded variation and $0\le m\le u\le v$. Define $w_m(t)=W(t)+\delta\int_m^t V(t-z)W'(z)\,dz$. With $\nu$ the signed negative-jump Lévy measure,
--
--   $$
--   \int_0^\infty\left(\int_{(-\infty,-s)}W(s+y+m)\nu(dy)\right)\left(\frac{V(v-m-s)V(u-m)}{V(v-m)}-V(u-m-s)\right)ds=-\frac{V(u-m)}{V(v-m)}w_m(v)+w_m(u).
--   $$
--
--
--
--   **Proposition 18: bounded-variation two-sided resolvent.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For $a>0$ and $0\le x,b\le a$, the density of the resolvent killed at $T_0^-\wedge T_a^+$ is zero outside $[0,a]$ and on $[0,a]$ equals
--
--   $$
--   \frac{w(x,0)}{w(a,0)}k(a,y)-k(x,y).
--   $$
--
--    In addition, $X$ has bounded variation.
--
--   **Corollary 19: bounded-variation full resolvent.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $p=\Phi(q)$ and $r=\varphi(q)$ for the greatest nonnegative roots of $\psi(\theta)=q$ and $\psi(\theta)-\delta\theta=q$. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $h(x)=e^{px}+\delta p\int_b^x e^{pz}V(x-z)\,dz$. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For all real $x,b$, the full resolvent (killing time infinity) has density
--
--   $$
--   e^{-pb}h(x)\frac{r-p}{p}C(y)-k(x,y),
--   $$
--
--    where $C(y)=e^{-r(y-b)}/\delta$ for $y\ge b$ and $C(y)=e^{rb}L_r(z\mapsto W'(z-y))$ for $y<b$. In addition, $X$ has bounded variation.
--
--   **Lemma 20: convergence of approximating resolvent densities.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $X_n$ be a sequence of bounded-variation spectrally negative Lévy processes on the same probability space (with their own filtrations), each satisfying the drift constraint for $\delta$, converging almost surely uniformly on each compact time interval to $X$; if $X$ has unbounded variation their bounded-variation drifts tend to infinity. For the same initial reserve $x$ and threshold $b$, let $U_n$ be their strong solutions. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $p=\Phi(q)$ and $r=\varphi(q)$ for the greatest nonnegative roots of $\psi(\theta)=q$ and $\psi(\theta)-\delta\theta=q$. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $h(x)=e^{px}+\delta p\int_b^x e^{pz}V(x-z)\,dz$. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. Assume $X$ has unbounded variation. Define $f(y)=e^{-pb}h(x)(r-p)C(y)/p-k(x,y)$, where $C(y)=e^{-r(y-b)}/\delta$ for $y\ge b$ and $C(y)=e^{rb}L_r(z\mapsto W'(z-y))$ for $y<b$. Define $f_n$ by the same formula with the scale functions and greatest nonnegative roots of $X_n$ and its shifted exponent. Then $f_n(y)\to f(y)$ for Lebesgue-almost every $y$. For every real $l\le u$, the full discounted resolvent of $U_n$ on $[l,u]$ converges to $\int_{[l,u]}f(y)\,dy$ as a nonnegative extended integral.
--
--   **Lemma 21: atom-free approximation limits in unbounded variation.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $X_n$ be a sequence of bounded-variation spectrally negative Lévy processes on the same probability space (with their own filtrations), each satisfying the drift constraint for $\delta$, converging almost surely uniformly on each compact time interval to $X$; if $X$ has unbounded variation their bounded-variation drifts tend to infinity. For the same initial reserve $x$ and threshold $b$, let $U_n$ be their strong solutions. Let $U$ be a jointly measurable càdlàg process to which $U_n$ converges almost surely uniformly on each compact time interval. Assume $X$ has unbounded variation. For every real $a$, $P(U_t=a)=0$ for Lebesgue-almost every $t>0$.
--
--   **Corollary 22: absence of fixed-level occupation atoms.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. For each real $a$, $P(U_t=a)=0$ for Lebesgue-almost every $t>0$.
--
--   **Equation (10.25): discounted threshold dividends.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $r=\varphi(q)$ for the greatest nonnegative root of $\psi(\theta)-\delta\theta=q$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. For $x,b\ge0$, the expected discounted dividends until ruin, paid at rate $\delta$ above $b$, are finite and equal the nonnegative real quantity
--
--   $$
--   D(x)=\frac{\delta}{q}(1-Z_V(x-b))+\frac{w(x,0)}{re^{rb}L_r(W')},\qquad Z_V(t)=1+q\int_0^tV(y)\,dy.
--   $$
--
--
--
--   **Section 10: smooth pasting at the refraction threshold.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $r=\varphi(q)$ for the greatest nonnegative root of $\psi(\theta)-\delta\theta=q$. Let $b>0$ and suppose both scale functions are continuously differentiable on $(0,\infty)$. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. Let $D(x)=\delta(1-Z_V(x-b))/q+w(x,0)/(re^{rb}L_r(W'))$, where $Z_V(t)=1+q\int_0^tV(y)\,dy$. Then $D$ is differentiable at $b$ if and only if $X$ has unbounded variation or $re^{rb}L_r(W')=W'(b)$.
--
--   **Section 10: joint overshoot and undershoot at ruin.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $W,V$ be the zero-scale functions, $x,b\ge0$, and assume $X_1$ is integrable with mean greater than $\delta$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. For Borel sets $A\subset(-\infty,0)$ and $B\subset[0,\infty)$,
--
--   $$
--   P(T_0^-<\infty,\ U_{T_0^-}\in A,\ U_{T_0^--}\in B)=\int_B\nu(\{z:y+z\in A\})\left[w(x,0)\frac{1-\delta W(b-y)}{1-\delta W(b)}-k(x,y)\right]dy.
--   $$
--
--    The integral is interpreted as an extended nonnegative integral, using the positive part of the displayed density.
--
--   **Theorem 23: classical two-sided exit, killed resolvent and overshoot identity.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Assume $X$ is not the negative of a subordinator. Fix $q\ge0$, its scale function $W$, and $a>0$. Write $U_t=x+X_t$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For every $x\le a$, $\mathbb E[e^{-qT_a^+};T_a^+<T_0^-]=W(x)/W(a)$. For every $x\in[0,a]$, the resolvent killed at $T_0^-\wedge T_a^+$ has density $d_x(y)=W(x)W(a-y)/W(a)-W(x-y)$ on $[0,a]$ and zero elsewhere. For every such $x$ and all nonnegative bounded measurable $f,g$ with $X$ of bounded variation or $f(0)g(0)=0$,
--
--   $$
--   \mathbb E[e^{-qT_0^-}f(U_{T_0^-})g(U_{T_0^--});T_0^-<T_a^+]=\int_0^a\int_{(-\infty,-y)} f(y+s)g(y)d_x(y)\nu(ds)\,dy.
--   $$
--
--
--
--   **Section 8: convolution identity for the drift shift.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. For each $a\ge0$,
--
--   $$
--   \delta\int_0^aV(a-y)W(y)\,dy=\int_0^aV(y)\,dy-\int_0^aW(y)\,dy.
--   $$
--
--
--
--   **Example 1: stable process with linear drift.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Suppose $1<\alpha<2$, $c>\delta$, $\psi(\theta)=\theta^\alpha+c\theta$ for every $\theta\ge0$, and $x,b\ge0$. Put $E_\beta(z)=\sum_{n=0}^\infty z^n/\Gamma(\beta n+1)$ for $\beta=\alpha-1$. The defining series converges at every real $z$. The zero-scale functions of $X$ and its shifted exponent are respectively $(1-E_\beta(-ct^\beta))/c$ and $(1-E_\beta(-(c-\delta)t^\beta))/(c-\delta)$ for $t\ge0$, extended by zero below zero. With $G(t)=1-E_\beta(-(c-\delta)t^\beta)$ for $t\ge0$ and zero for $t<0$,
--
--   $$
--   P(T_0^-<\infty)=1-\frac{c-\delta}{c-\delta+\delta E_\beta(-cb^\beta)}\left[1-E_\beta(-cx^\beta)-\frac{c\delta\beta}{c-\delta}\int_b^xG(x-y)E_\beta'(-cy^\beta)y^{\beta-1}\,dy\right].
--   $$
--
--    Here $T_0^-$ is the first strict negative entrance time.
--
--   **Example 2: hyper-exponential scale functions and threshold dividends.**
--
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $p=\Phi(q)$ and $r=\varphi(q)$ for the greatest nonnegative roots of $\psi(\theta)=q$ and $\psi(\theta)-\delta\theta=q$. Suppose $X$ is of bounded variation with premium rate $c>\delta$ and its negative claim magnitudes have Lévy density $\lambda\sum_{i=1}^{N}A_i\alpha_i e^{-\alpha_i y}$ for $y>0$, where $N\ge1$, $\lambda>0$, $A_i,\alpha_i>0$, $\sum_iA_i=1$, the rates are distinct and $c>\lambda\sum_i A_i/\alpha_i$. Take $x,b\ge0$. Its Laplace exponent for nonnegative arguments equals the rational function $\psi_*(t)=ct-\lambda+\lambda\sum_i A_i\alpha_i/(\alpha_i+t)$. There exist two lists of distinct real roots $\theta_0,\ldots,\theta_N$ and $\rho_0,\ldots,\rho_N$, disjoint from one another and from the poles $-\alpha_i$, exhausting the solutions of $\psi_*(t)=q$ and $\psi_*(t)-\delta t=q$ respectively away from the poles. The first roots are $p$ and $r$; all others are negative. All roots are simple. Let $D_i=1/\psi_*'(\theta_i)$, $E_j=1/(\psi_*'(\rho_j)-\delta)$ and $F=r\sum_iD_i\theta_i e^{\theta_i b}/(r-\theta_i)$. Then $F>0$ and, for $t\ge0$, $W(t)=\sum_iD_i e^{\theta_i t}$ and $V(t)=\sum_j E_j e^{\rho_j t}$. Also $\sum_i E_0D_i\theta_i e^{\theta_i b}/(\rho_0-\theta_i)/F-E_0/\rho_0=0$. The expected discounted threshold dividends until ruin equal
--
--   $$
--   D(x)=\begin{cases}\displaystyle\frac{\sum_i D_i e^{\theta_i x}}F,&x\le b,\\ \displaystyle\frac\delta q+\delta\sum_j\left(\frac{\sum_i E_jD_i\theta_i e^{\theta_i b}/(\rho_j-\theta_i)}F-\frac{E_j}{\rho_j}\right)e^{\rho_j(x-b)},&x>b.\end{cases}
--   $$
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf Original conjunction of the paper's formalisation milestones.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.main_results :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ),
      ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 ≤ q),
      ∃ (W V : ℝ → ℝ) (p r : ℝ), IsScaleFunction X q W ∧
      IsScale (fun θ => X.ψ θ - δ*θ) q V ∧
      IsRoot X.ψ q p ∧ IsRoot (fun θ => X.ψ θ - δ*θ) q r ∧
      (0 < q → 0 < p ∧ p < r)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a),
      exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0 / w W V δ b a 0 ∧
    exitValue P q (lower U 0) {ω | lower U 0 ω < upper U a ω} =
      z W V q δ b x - z W V q δ b a / w W V δ b a 0 * w W V δ b x 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p)
    (a : ℝ) (hx : x ≤ a) (hb : b ≤ a),
      exitValue P q (upper U a) Set.univ = h V δ b p x / h V δ b p a) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      exitValue P q (lower U 0) Set.univ =
      z W V q δ b x -
        q * tailLaplace W r b / tailLaplace (deriv W) r b * w W V δ b x 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) 0 V)
    (hm : Integrable (X.X 1) P)
    (hprofit : δ < ∫ ω, X.X 1 ω ∂P) (hx : 0 ≤ x) (hb : 0 ≤ b),
      exitValue P 0 (lower U 0) Set.univ =
      1 - ((∫ ω, X.X 1 ω ∂P) - δ) / (1 - δ * W b) * w W V δ b x 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a),
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      HasDensity P U q (lower U 0) (downDensity W V δ b r x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p)
    (a : ℝ) (hx : x ≤ a) (hb : b ≤ a),
      HasDensity P U q (upper U a) (upDensity W V δ b p a x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r),
      HasDensity P U q (fun _ => ⊤) (fullDensity W V δ b p r x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      exitValue P q (lower U 0)
      {ω | U (lower U 0 ω).toNNReal ω = 0} =
      if x = 0 ∧ ¬ X.BoundedVariation then 1
      else if X.σ = 0 then 0
      else X.σ^2/2 * (rightDeriv W x +
        δ * (∫ z in b..x, V (x-z)*iteratedDeriv 2 W z) -
        tailLaplace (iteratedDeriv 2 W) r b / tailLaplace (deriv W) r b *
          w W V δ b x 0)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n)),
      ∃ U : ℝ≥0 → Ω → ℝ, Regular U ∧ UniformOnCompacts P Un U) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U)
    (hatom : NoOccupationAtom P U b),
      IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (m u v : ℝ) (hm : 0 ≤ m) (hmu : m ≤ u) (huv : u ≤ v),
      (∫ s in Ioi (0 : ℝ),
      (∫ y in Iio (-s), W (s+y+m) ∂X.ν) *
        (V (v-m-s) / V (v-m) * V (u-m) - V (u-m-s))) =
      -V (u-m) / V (v-m) * w W V δ m v 0 + w W V δ m u 0) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a),
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r),
      HasDensity P U q (fun _ => ⊤) (fullDensity W V δ b p r x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (Wn Vn : ℕ → ℝ → ℝ) (pn rn : ℕ → ℝ)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ - δ*θ) q (Vn n))
    (hpn : ∀ n, IsRoot (Xn n).ψ q (pn n))
    (hrn : ∀ n, IsRoot (fun θ => (Xn n).ψ θ - δ*θ) q (rn n)),
      (∀ᵐ y ∂volume, Tendsto
      (fun n => fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y)
      atTop (𝓝 (fullDensity W V δ b p r x y))) ∧
    ∀ l u : ℝ, l ≤ u →
      Tendsto (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u))
        atTop (𝓝 (∫⁻ y in Icc l u, ENNReal.ofReal (fullDensity W V δ b p r x y)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U),
      ∀ a : ℝ, NoOccupationAtom P U a) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U),
      ∀ a : ℝ, NoOccupationAtom P U a) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      ENNReal.ofReal δ * occupation P U q (lower U 0) (Ioi b) =
      ENNReal.ofReal (dividendFormula W V q δ b r x) ∧
      0 ≤ dividendFormula W V q δ b r x) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (b : ℝ) (hb : 0 < b)
    (hWreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hVreg : ContDiffOn ℝ 1 V (Ioi 0)),
      DifferentiableAt ℝ (dividendFormula W V q δ b r) b ↔
      ¬ X.BoundedVariation ∨ r * Real.exp (r*b) * tailLaplace (deriv W) r b = deriv W b) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) 0 V)
    (hm : Integrable (X.X 1) P) (hprofit : δ < ∫ ω, X.X 1 ω ∂P)
    (hx : 0 ≤ x) (hb : 0 ≤ b)
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAneg : A ⊆ Iio 0) (hBpos : B ⊆ Ici 0),
      P {ω | lower U 0 ω < ⊤ ∧ U (lower U 0 ω).toNNReal ω ∈ A ∧
      leftValue U (lower U 0 ω).toNNReal ω ∈ B} =
      ∫⁻ y in B, X.ν {z | y+z ∈ A} *
        ENNReal.ofReal (w W V δ b x 0 * (1-δ*W (b-y))/(1-δ*W b) -
          kernel W V δ b x y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a),
      (∀ x ≤ a, let U := baseProcess X x
      exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} = W x / W a) ∧
    (∀ x ∈ Icc 0 a, let U := baseProcess X x
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
        (baseDensity W a x)) ∧
    (∀ x ∈ Icc 0 a, ∀ f g : ℝ → ℝ,
      Measurable f → Measurable g →
      (∀ y, 0 ≤ f y ∧ 0 ≤ g y) →
      (∃ M : ℝ, ∀ y, f y ≤ M ∧ g y ≤ M) →
      (X.BoundedVariation ∨ f 0 * g 0 = 0) →
      let U := baseProcess X x
      (∫ ω, if lower U 0 ω < upper U a ω then
        Real.exp (-q*(lower U 0 ω).toReal) *
          f (U (lower U 0 ω).toNNReal ω) *
          g (leftValue U (lower U 0 ω).toNNReal ω) else 0 ∂P) =
        ∫ y in Icc 0 a, (∫ s in Iio (-y), f (y+s) * g y ∂X.ν) *
          baseDensity W a x y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 ≤ a),
      δ * (∫ y in (0 : ℝ)..a, V (a-y)*W y) =
      (∫ y in (0 : ℝ)..a, V y) - (∫ y in (0 : ℝ)..a, W y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (α c : ℝ) (hα : 1 < α) (hα2 : α < 2) (hc : δ < c)
    (hψ : ∀ θ ≥ (0 : ℝ), X.ψ θ = Real.rpow θ α + c*θ)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      (∀ y : ℝ, Summable
      (fun n : ℕ => y^n / Real.Gamma ((α-1)*(n : ℝ)+1))) ∧
    IsScaleFunction X 0 (stableScale α c) ∧
    IsScale (fun θ => X.ψ θ - δ*θ) 0 (stableScale α (c-δ)) ∧
    exitValue P 0 (lower U 0) Set.univ =
      1 - (c-δ)/(c-δ+δ*mittagLeffler (α-1) (-c*Real.rpow b (α-1))) *
        (1-mittagLeffler (α-1) (-c*Real.rpow x (α-1)) -
          c*δ*(α-1)/(c-δ) * (∫ y in b..x,
            (if 0 ≤ x-y then
              1-mittagLeffler (α-1) (-(c-δ)*Real.rpow (x-y) (α-1)) else 0) *
            deriv (mittagLeffler (α-1)) (-c*Real.rpow y (α-1)) *
              Real.rpow y (α-2)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (n : ℕ) (c l : ℝ) (A α : Fin (n+1) → ℝ)
    (hl : 0 < l) (hc : δ < c)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i)
    (hsum : ∑ i, A i = 1) (hdist : Function.Injective α)
    (hBV : X.BoundedVariation) (hdrift : X.drift = c)
    (hν : X.ν = volume.withDensity (fun y : ℝ => if y < 0 then
      ENNReal.ofReal (l * ∑ i, A i * α i * Real.exp (α i*y)) else 0))
    (hprofit : l * (∑ i, A i / α i) < c)
    (hx : 0 ≤ x) (hb : 0 ≤ b),
      let ψ := hyperExponent c l A α
    (∀ θ ≥ (0 : ℝ), X.ψ θ = ψ θ) ∧
    ∃ θ ρ : Fin (n+2) → ℝ,
      Function.Injective θ ∧ Function.Injective ρ ∧
      θ 0 = p ∧ ρ 0 = r ∧
      (∀ i, i ≠ 0 → θ i < 0 ∧ ρ i < 0) ∧
      (∀ i j, θ i ≠ -α j ∧ ρ i ≠ -α j) ∧
      (∀ i, ψ (θ i) = q ∧ ψ (ρ i) - δ*ρ i = q) ∧
      (∀ i j, θ i ≠ ρ j) ∧
      (∀ t : ℝ, (∀ j, t ≠ -α j) →
        ((ψ t = q ↔ ∃ i, t = θ i) ∧
          (ψ t - δ*t = q ↔ ∃ i, t = ρ i))) ∧
      (∀ i, deriv ψ (θ i) ≠ 0 ∧ deriv ψ (ρ i) - δ ≠ 0) ∧
      let D := fun i => 1 / deriv ψ (θ i)
      let E := fun j => 1 / (deriv ψ (ρ j) - δ)
      let F := r * ∑ i, D i * θ i * Real.exp (θ i*b) / (r-θ i)
      (∀ t ≥ (0 : ℝ), W t = ∑ i, D i * Real.exp (θ i*t)) ∧
      (∀ t ≥ (0 : ℝ), V t = ∑ j, E j * Real.exp (ρ j*t)) ∧
      0 < F ∧
      ((∑ i, E 0 / (ρ 0-θ i) * D i * θ i * Real.exp (θ i*b))/F -
        E 0 / ρ 0 = 0) ∧
      ENNReal.ofReal δ * occupation P U q (lower U 0) (Ioi b) =
        ENNReal.ofReal (if x ≤ b then (∑ i, D i * Real.exp (θ i*x))/F
          else δ/q + δ * ∑ j, ((∑ i, E j / (ρ j-θ i) * D i * θ i *
            Real.exp (θ i*b))/F - E j/ρ j)*Real.exp (ρ j*(x-b)))) := by sorry
