-- Prove2me | Theorems.hex_43.hex_8d.Thm_SymBoolFunc_norm_annApprox_sub_le
-- name    : SymBoolFunc.norm_annApprox_sub_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:15.716029+00:00
-- url     : https://prove2.me/theorems/438d886f-877d-5d4f-a364-4114cc5b98e9
-- title:
--   Taylor remainder bound for $|A(\lambda(x))-G_A(x)|$ near $x=u$
-- statement:
--   Let $A$, $n$, $u>0$ and the multiset $Z$ be as follows: $A$ is a complex polynomial with $\|A\|_1=\sum_i|A_i|$, $n\ge0$ is an integer, and every $\zeta\in Z$ satisfies $|u-\zeta|\ge\frac78u$; $|Z|$ is the size of $Z$ with multiplicity. Let $Q(x)=\prod_{\zeta\in Z}(x-\zeta)/(u-\zeta)$, $\lambda(x)=(x-n)/(x+n)$, let $\mathsf g_j$ be the Taylor coefficients at $u$ of $A(\lambda(x))/Q(x)$, and for an integer $N_T\ge0$ put
--   $$G_A(x)=Q(x)\sum_{j=0}^{N_T}\mathsf g_j(x-u)^j .$$
--   Then for every real $\varsigma\le u/4$ and every complex $x$ with $|x-u|\le\varsigma$,
--   $$|A(\lambda(x))-G_A(x)|\le2\|A\|_1\,9^{|Z|}\,(2\varsigma/u)^{N_T+1}.$$
--
--   This is the second estimate of Section 9.3. It is used in Step 2 of Theorem 9.2 on the part of the circle $|z|=q_t$ where the coordinate $x(z)$ is close to $u$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.3, second bound in 'Approximating the annihilator with prescribed zeros'. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AnnihilatorApprox.lean#L281-L347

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

namespace SymBoolFunc

open Polynomial Finset Metric

section Bounds

variable {A : ℂ[X]} {n : ℕ} {u : ℝ} {Z : Multiset ℂ}

theorem norm_annApprox_sub_le (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖)
    (NT : ℕ) {ς : ℝ} (hς : ς ≤ u / 4) {x : ℂ} (hx : ‖x - u‖ ≤ ς) :
    ‖A.eval (lamCoord n x) - (annApprox A n u Z NT).eval x‖ ≤
      2 * coeffL1Norm A * 9 ^ Multiset.card Z * (2 * ς / u) ^ (NT + 1) := by sorry

end Bounds

end SymBoolFunc
