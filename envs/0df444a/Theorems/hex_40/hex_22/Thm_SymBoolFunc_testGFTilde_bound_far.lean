-- Prove2me | Theorems.hex_40.hex_22.Thm_SymBoolFunc_testGFTilde_bound_far
-- name    : SymBoolFunc.testGFTilde_bound_far
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:15.776475+00:00
-- url     : https://prove2.me/theorems/40222a10-452c-5feb-8961-b6769000fd9f
-- title:
--   Bound for $\widetilde{\mathcal S}_f$ on the far part of the contour
-- statement:
--   Let $n\ge1$, let $f$ be a complex polynomial, and let $\tau,\alpha,\rho,\theta$ be real numbers with
--   $0<\alpha$, $4\tau\le\alpha\le1/16$, $|\rho|\le\tau$, and $\alpha\le\operatorname{dist}(\theta,2\pi\mathbb Z)$. Put $z=-e^{\rho+i\theta}$ and assume $z\ne1$ and $\deg f\le n\alpha^2/2$. Let $\bar n=\lfloor n/2\rfloor$, $\widetilde{\mathcal S}_f(z)=z^{\bar n}\mathcal S_f(1/z)$ where $\mathcal S_f(z)=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)z^k$, and $\|G\|_{x_0}=\max_{|x|\le x_0}|G(x)|$. Then, with $x_0=\frac43n\alpha$ and $\mathcal B$ the binomial transform,
--   $$\bigl|\widetilde{\mathcal S}_f(-e^{\rho+i\theta})\bigr|\le e^{\tau/2}\,\|\mathcal Bf\|_{x_0}\,\bigl(2\cos(\alpha/2)\bigr)^n\,e^{n\tau^2/2}.$$
--
--   This is the last step of the proof of Lemma 7.4: the bound for $\widetilde{\mathcal S}_f$ on the boundary of the far annular sector $\{-e^{\rho'+i\theta'}:|\rho'|\le\tau,\ \alpha\le|\theta'|\le\pi\}$.
--
--   **Formalization Note.** The angular condition is written `α ≤ angDist θ`, where `angDist θ` $=|\arg e^{i\theta}|$ is the distance from $\theta$ to $2\pi\mathbb Z$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.4, last step of the proof of Lemma 7.4 (equation (7.5), eq:far-sector-expansion). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/FarSector.lean#L72-L179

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

theorem testGFTilde_bound_far {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {τ α ρ θ : ℝ}
    (hα0 : 0 < α) (hτα : 4 * τ ≤ α) (hα : α ≤ 1 / 16) (hρ : |ρ| ≤ τ) (hθ : α ≤ angDist θ)
    (hz1 : -Complex.exp (ρ + θ * Complex.I) ≠ 1)
    (hdeg : (f.natDegree : ℝ) ≤ n * α ^ 2 / 2) :
    ‖testGFTilde n f (-Complex.exp (ρ + θ * Complex.I))‖ ≤
      Real.exp (τ / 2) * polyDiskNorm (binTransform n f) (4 / 3 * n * α) *
        (2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2) := by sorry

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc
