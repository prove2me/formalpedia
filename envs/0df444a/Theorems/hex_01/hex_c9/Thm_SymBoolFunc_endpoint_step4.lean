-- Prove2me | Theorems.hex_01.hex_c9.Thm_SymBoolFunc_endpoint_step4
-- name    : SymBoolFunc.endpoint_step4
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:16.308027+00:00
-- url     : https://prove2.me/theorems/01c9d6e1-e967-5fbf-9d2f-f0ba946458ed
-- title:
--   Step 4 of Theorem 9.2 (the opposite end)
-- statement:
--   Throughout, $S$ is a standing profile (a nonconstant Boolean profile on $0,\dots,n$ with deficit at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $\ell=\log(n+3)$), $C$ is central-recurrence data (a rational two-sided sequence $y$ with minimal polynomial $P$ of degree $d$, Theorem 4.1), and $W$ is a working block: an integer $0\le t<n/2$ with $y_k=Z_k$ for $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$ (hypothesis (W)). Write $\bar n=\lfloor n/2\rfloor$, $\kappa=u/n$, $S=u^2/n$, $w=u/u_0$, $q_t=t/(n-t)$, $\mathfrak e=Z_t-y_t$, and $\alpha_t$ for the defect angle, $(2\cos(\alpha_t/2))^n=\binom nt$. $F$ is a filter at threshold $\eta$ (Definition 6.2; it includes $u\le n/128$), with filtered word $X$, retained recurrence $v$, filtered defects $E=X-v$, number $K$ of removed roots, retained factor $P_{\rm ret}$ of $P$, and polynomial $\mathcal D^\sharp$. $A=\sum_{i=0}^{d_A}A_iz^i$ is a short integer annihilator of $y$ (Lemma 5.1: $P\mid A$, $d_A<2d$, $A_0\ne0$, $\|A\|_1\le 8d^2$), viewed as a complex polynomial, with $\|A\|_1=\sum_i|A_i|$. Let $m\ge1$ be an integer; $f(x)=\psi_{m,q_t}\bigl((x-u)/2\bigr)$ is the endpoint test of Section 9.2, where $\psi_{m,q}(j)=\sum_{a=0}^{m}(-1)^a\binom ma q^{m-a}(1-q)^a\binom{j-1}a$, and $V_H=\bigl(24(1+(1-q_t)\cdot 8.5u/m)\bigr)^m$. $\mathcal Z$ is a finite multiset of complex numbers, $|\mathcal Z|$ its size counted with multiplicity, $Q(x)=\prod_{\zeta\in\mathcal Z}\frac{x-\zeta}{u-\zeta}$, and $G_A(x)=Q(x)\sum_{j=0}^{16m}\mathsf g_j(x-u)^j$, where $\mathsf g_j$ are the Taylor coefficients at $x=u$ of $A(\lambda(x))/Q(x)$ and $\lambda(x)=(x-n)/(x+n)$. The test $f_A$ is any polynomial with $\mathcal Bf_A=G_A\cdot\mathcal Bf$, where $\mathcal B$ is the binomial transform (3.4). Assume
--   1. $t\ge1$, $t\le\bar n$, $1\le u\le n/128$, and $m(n+1)\le2u^2$;
--   2. every $\zeta\in\mathcal Z$ satisfies $|u-\zeta|\ge\frac78u$ and $|x-\zeta|\le20|u-\zeta|$ for all complex $|x|\le15.5u$;
--   3. $\mathcal Z$ contains $-u$ with multiplicity at least $4m$;
--   4. $|\mathcal Z|+16m+m\le(15u)^2/(2n)$.
--
--   Then, with $\gamma'_k=[z^k]\mathcal S_{f_A}$,
--   $$\Bigl|\sum_{k=\bar n+1}^{n}\gamma'_kE_k\Bigr|\le(n+1)\binom nt\,M_0\Bigl(\Bigl(\frac{2m}{u^2/(4n)}\Bigr)^{2m}+e^{-u^2/(4n)}+e^{-50n(u/n)^2}\Bigr)\Bigl(\sum_{k=n-t}^{n}q_t^{\,k-(n-t)}|E_k|+\sum_{t<k<n-t}q_t^{\,k-(n-t)}|E_k|\Bigr),$$
--   where $M_0=\|A\|_1\,60^{|\mathcal Z|}\,34^{16m+1}\,V_H$ is the bound (9.5).
--
--   This is the estimate of Step 4 for the last term of the split (9.8): the zero of order $\beta=4m$ at $x=-u$ makes the test vector $\gamma'$ small near the opposite end $n-t$.
--
--   **Formalization Note.** The threshold $\eta$ of the filter is arbitrary here; $G_A$ is `annApprox A n u Z (16m)`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 4 of the proof of Theorem 9.2. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L339-L407

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

theorem endpoint_step4 (F : FilterData C W η) (A : ShortAnnihilator C) {m : ℕ} (hm1 : 1 ≤ m)
    (ht1 : 1 ≤ W.t) (hnb : W.t ≤ n / 2) (hu128 : ((n - 2 * W.t : ℕ) : ℝ) ≤ n / 128)
    (hu1 : 1 ≤ n - 2 * W.t)
    (hmn : (m : ℝ) * (n + 1) ≤ 2 * ((n - 2 * W.t : ℕ) : ℝ) ^ 2) {Z : Multiset ℂ}
    (hZ1 : ∀ ζ ∈ Z, 7 / 8 * ((n - 2 * W.t : ℕ) : ℝ) ≤ ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖)
    (hZ20 : ∀ ζ ∈ Z, ∀ x : ℂ, ‖x‖ ≤ 31 / 2 * ((n - 2 * W.t : ℕ) : ℝ) →
      ‖x - ζ‖ ≤ 20 * ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖)
    (hrep : Multiset.replicate (4 * m) (-((((n - 2 * W.t : ℕ) : ℝ)) : ℂ)) ≤ Z)
    {fA : ℂ[X]} (hfA : binTransform n fA =
      annApprox A.Ac n ((n - 2 * W.t : ℕ) : ℝ) Z (16 * m) *
        binTransform n (endpointTest m W.qt ((n - 2 * W.t : ℕ) : ℝ)))
    (hD : ((Multiset.card Z + 16 * m + m : ℕ) : ℝ) ≤
      (15 * ((n - 2 * W.t : ℕ) : ℝ)) ^ 2 / (2 * n)) :
    ‖∑ k ∈ Ico (n / 2 + 1) (n + 1), (testGF n fA).coeff k * F.E k‖ ≤
      (n + 1) * n.choose W.t *
        ((coeffL1Norm A.Ac * 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) *
            endVH m W.qt ((n - 2 * W.t : ℕ) : ℝ)) *
          ((((2 * m : ℕ) : ℝ) / (((n - 2 * W.t : ℕ) : ℝ) ^ 2 / (4 * n))) ^ (2 * m) +
            Real.exp (-(((n - 2 * W.t : ℕ) : ℝ) ^ 2 / (4 * n))) +
            Real.exp (-(50 * n * (((n - 2 * W.t : ℕ) : ℝ) / n) ^ 2)))) *
      (∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ +
        ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖) := by sorry

end SymBoolFunc
