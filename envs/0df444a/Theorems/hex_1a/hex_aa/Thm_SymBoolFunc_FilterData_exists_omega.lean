-- Prove2me | Theorems.hex_1a.hex_aa.Thm_SymBoolFunc_FilterData_exists_omega
-- name    : SymBoolFunc.FilterData.exists_omega
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:51.262253+00:00
-- url     : https://prove2.me/theorems/1aaa9b04-0b34-54f1-96eb-c693ae4dd8d2
-- title:
--   Lemma 6.3(d),(e) (The filter): the outward modes $\omega$
-- statement:
--   **Setting.** As in Sections 4–6: fix $\Lambda_*$, $n$ and a nonconstant profile $F$ on $\{0,\dots,n\}$ whose degree deficit is at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $\ell=\log(n+3)$, with sign word $Z_k=2F(k)-1$ for $0\le k\le n$ (and $Z_k=0$ otherwise); fix the central recurrence of Theorem 4.1 (a two-sided rational sequence $y$ with minimal polynomial $P$ of degree $1\le d\le C_dM^2\ell$, equal to $Z$ on a centered block of length at least $u_0$); fix a working block, i.e. an integer $t$ with $2t<n$, $u=n-2t$, $y_k=Z_k$ on $I=\{t+1,\dots,n-t-1\}$ and $u-1\ge u_0$ (condition (W)); put $\kappa=u/n$, $\sigma=128\kappa$ and $\mathfrak e=Z_t-y_t$. Finally fix a filter at threshold $\eta$ (Definition 6.2): $u\le n/128$, $0<\eta\le\sigma/8$, the removed roots $\lambda_1,\dots,\lambda_K$ of $P$ (with multiplicity) are those of drift $|\log|\lambda_i||>\eta$, the moved poles $\mu_i=-e^{\tau_i+i\theta_i}$ are pairwise distinct with $\max(2|\rho_i|,\sigma)\le\tau_i\le2\max(2|\rho_i|,\sigma)$; $\mathcal C(z)=\prod_i(1-z/\lambda_i)$, $\mathcal D(z)=\prod_i(1-z/\mu_i)$, $\mathcal C/\mathcal D=\sum_j\phi_jz^j$, the filtered word is $X_k=\sum_{j=0}^{n}\phi_jZ_{k+j}$, and $v$ is the retained recurrence of Lemma 6.3(c).
--
--   **Statement.** If $K+1<u$, then there is a two-sided sequence $\omega:\mathbb Z\to\mathbb C$ such that
--   1. $\mathcal D(\mathsf S)\,\omega=0$, where $(\mathsf S\omega)_k=\omega_{k+1}$;
--   2. $X_k=v_k+\omega_k$ for every integer $t<k<n-t$ (i.e. on $I$);
--   3. $$X_t-v_t=\mathfrak e+\omega_t .$$
--
--   The sequence $\omega$ collects the outward modes produced by the moved poles $\mu_i$; Proposition 6.6 (Separation) separates it from $v$, and the identity at $t$ yields part (e) of Proposition 6.7 (Heights).
--
--   **Formalization Note.** Part (e) of the paper assumes the defect hypothesis (D) $y_t\ne Z_t$; the identity in item 3 holds without it, with $\mathfrak e=Z_t-y_t$ (which is $0$ if there is no defect). The filtered word is defined for all integers $k$ with $Z$ extended by $0$ outside $0,\dots,n$; the retained recurrence is $R(\mathsf S)y_{\rm ret}$ for a polynomial $R\equiv\mathcal C/\mathcal D$ modulo the retained factor of $P$, which agrees with the paper's $v_k=\sum_j\phi_jy_{{\rm ret},k+j}$. The data are packaged in the structures `Standing`, `CentralData`, `WorkingBlock` and `FilterData`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.2, Lemma 6.3 (lem:filter-properties), parts (d) and (e). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RationalFilter.lean#L481-L567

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

theorem exists_omega (hK : F.K + 1 < W.u) : ∃ ω : ℤ → ℂ, TwoSidedPolynomialRecurrence ω F.Df ∧
    (∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.X k = F.v k + ω k) ∧
    F.X W.t - F.v W.t = W.e + ω W.t := by sorry

end FilterData

end SymBoolFunc
