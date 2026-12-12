-- Prove2me | Theorems.hex_01.hex_47.Thm_SymBoolFunc_exists_rationalCentralBlock
-- name    : SymBoolFunc.exists_rationalCentralBlock
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.333179+00:00
-- url     : https://prove2.me/theorems/01475f7a-9d09-5e0b-a42f-52b9fb8a2ac8
-- title:
--   Rational central block: the analytic and linear-algebraic core of Theorem 4.1
-- statement:
--   Let $n\ge8$, let $F$ be a nonconstant Boolean profile on $\{0,\dots,n\}$ with sign word $Z_k=2F(k)-1$, and let $r\ge1$ be an integer with $r\le n-\deg q_F$ (the deficit of $F$, where $q_F$ is the polynomial of degree at most $n$ interpolating $F$). Put $c_0=e^{-3/2}$, $\varepsilon_0=c_0\sqrt{r/n}$, $\kappa_0=c_0^2/256$ and
--   $$D=4+\Bigl\lceil\frac{32}{\varepsilon_0^2}\log\bigl(32(n+1)\bigr)\Bigr\rceil ,$$
--   and assume
--   $$3\,\varepsilon_0\,D\le\kappa_0\,r .$$
--   Then there exist integers $a\ge0$ and $N\ge0$, rational numbers $x_0,x_1,\dots$, a polynomial $P\in\mathbb Q[z]$ of degree $d$, and a polynomial $\mathcal A\in\mathbb C[z]$ such that:
--   1. $2a+N=n+1$, i.e. the block $a,\dots,a+N-1$ is centered in $\{0,\dots,n\}$;
--   2. $\frac{c_0}{32}\sqrt{nr}\le N\le n/4$;
--   3. $P$ is monic, $P(0)\ne0$, and $1\le d\le\bigl(10+224e^{3}\bigr)\frac nr\log n$;
--   4. the word satisfies the recurrence: $\sum_jp_j\,x_{k+j}=0$ for all $k\ge0$ with $k+d<N$, where $P=\sum_jp_jz^j$;
--   5. $\det(x_{i+j})_{0\le i,j<d}\ne0$;
--   6. (minimality) every nonzero $Q\in\mathbb Q[z]$ satisfying the recurrence on the word, in the sense of item 4 with $\deg Q$ in place of $d$, has $\deg Q\ge d$;
--   7. $a+k\le n$ and $x_k=Z_{a+k}$ for all $0\le k<N$;
--   8. $\deg\mathcal A\le n$, the coefficient of $z^{a+k}$ in $\mathcal A$ equals $x_k$ for $0\le k<N$, $|\mathcal A(z)|\le4(n+1)$ for $|z|=1$, and $|\mathcal A(-e^{i\theta})|\le3(n+1)e^{-\kappa_0r}$ for $|\theta|\le\varepsilon_0$.
--
--   This packages Sections 4.3–4.6: the central polynomial $\mathcal A$ is small on an arc about $-1$, so its large integer Hankel determinants vanish (Lemma 4.3), and symmetric trimming (Lemma 4.4) produces a regular minimal monic rational recurrence on a long centered block of the sign word. Theorem 4.1 follows by verifying the hypotheses for large $\Lambda$ (with $r$ the deficit scale) and extending the word to the two-sided solution of the recurrence.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Sections 4.3–4.6 (proof of Theorem 4.1, before the passage to a two-sided sequence); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CentralRationalStructure.lean#L97-L171

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure

namespace SymBoolFunc

open Polynomial Filter

theorem exists_rationalCentralBlock {n r : ℕ} {F : Profile n} (hF : Nonconstant F)
    (hn8 : 8 ≤ n) (hr0 : 0 < r) (hdef : r ≤ deficit F)
    (hdecay : 3 * smallArcRadius n r * centralDeterminantSize n r ≤ flatteningDecay * r) :
    Nonempty (RationalCentralBlock F r) := by sorry

end SymBoolFunc
