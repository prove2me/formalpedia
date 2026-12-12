-- Prove2me | Theorems.hex_3a.hex_6c.Thm_SymBoolFunc_FilterData_tests_vanish
-- name    : SymBoolFunc.FilterData.tests_vanish
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:51.364622+00:00
-- url     : https://prove2.me/theorems/3a6c501f-6c47-5561-92da-4b936b00d5a7
-- title:
--   Lemma 6.3(b) (The filter): tests whose transform is divisible by $\mathcal D^\sharp$ annihilate $X$
-- statement:
--   **Setting.** As in Sections 4–6: fix $\Lambda_*$, $n$ and a nonconstant profile $F$ on $\{0,\dots,n\}$ whose degree deficit is at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $\ell=\log(n+3)$, with sign word $Z_k=2F(k)-1$ for $0\le k\le n$ (and $Z_k=0$ otherwise); fix the central recurrence of Theorem 4.1 (a two-sided rational sequence $y$ with minimal polynomial $P$ of degree $1\le d\le C_dM^2\ell$, equal to $Z$ on a centered block of length at least $u_0$); fix a working block, i.e. an integer $t$ with $2t<n$, $u=n-2t$, $y_k=Z_k$ on $I=\{t+1,\dots,n-t-1\}$ and $u-1\ge u_0$ (condition (W)); put $\kappa=u/n$, $\sigma=128\kappa$ and $\mathfrak e=Z_t-y_t$. Finally fix a filter at threshold $\eta$ (Definition 6.2): $u\le n/128$, $0<\eta\le\sigma/8$, the removed roots $\lambda_1,\dots,\lambda_K$ of $P$ (with multiplicity) are those of drift $|\log|\lambda_i||>\eta$, the moved poles $\mu_i=-e^{\tau_i+i\theta_i}$ are pairwise distinct with $\max(2|\rho_i|,\sigma)\le\tau_i\le2\max(2|\rho_i|,\sigma)$; $\mathcal C(z)=\prod_i(1-z/\lambda_i)$, $\mathcal D(z)=\prod_i(1-z/\mu_i)$, $\mathcal C/\mathcal D=\sum_j\phi_jz^j$, the filtered word is $X_k=\sum_{j=0}^{n}\phi_jZ_{k+j}$, and $v$ is the retained recurrence of Lemma 6.3(c). Let $\mathcal D^\sharp(x)=\prod_{i=1}^K(x-x_{\mu_i})/(n-x_{\mu_i})$ with $x_\mu=n(1+\mu)/(1-\mu)$ be the polynomial of Lemma 3.3(d) for $\mathcal D$.
--
--   **Statement.** Let $f\in\mathbb C[x]$ be a test with $\deg f<r$ whose binomial transform $\mathfrak Bf$ (3.4) is divisible by $\mathcal D^\sharp$. Then
--   $$\langle f,X\rangle=\sum_{k=0}^n(-1)^k\binom nk f(n-2k)\,X_k\;=\;0 .$$
--
--   The filtered word thus inherits the vanishing of moments (3.2) of $Z$ for every test whose transform vanishes at the coordinates of the moved poles; this is how the filter enters the root count (Lemma 8.1) and the endpoint comparison (Theorem 9.2).
--
--   **Formalization Note.** The zero polynomial is allowed ($\deg 0=-\infty<r$).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.2, Lemma 6.3 (lem:filter-properties), part (b). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RationalFilter.lean#L586-L646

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem tests_vanish (f : ℂ[X]) (hf : f.degree < deficitScale Λs n)
    (hdvd : F.Dsharp ∣ binTransform n f) : testPairing n f F.X = 0 := by sorry

end FilterData

end SymBoolFunc
