-- Prove2me | Theorems.hex_28.hex_d6.Thm_SymBoolFunc_circleIntegral_tsum_zpow
-- name    : SymBoolFunc.circleIntegral_tsum_zpow
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:15.447576+00:00
-- url     : https://prove2.me/theorems/28d66305-22e9-586e-9619-4adc7c598ab9
-- title:
--   Term-by-term integration of an absolutely convergent Laurent series over a circle
-- statement:
--   Let $R>0$, let $(a_j)_{j\ge0}$ be complex numbers and $(e_j)_{j\ge0}$ integers such that
--   $\sum_{j\ge0}|a_j|\,R^{e_j}<\infty$. Then the function $z\mapsto\sum_{j\ge0}a_jz^{e_j}$ is integrable on the circle $|z|=R$, and
--   $$\oint_{|z|=R}\sum_{j\ge0}a_jz^{e_j}\,dz=2\pi i\sum_{j\,:\,e_j=-1}a_j ,$$
--   with the circle positively oriented.
--
--   Auxiliary to the contour identity (Lemma 7.2): it identifies each circle integral there with the constant term of a product of Laurent series.
--
--   **Formalization Note.** Integrability is Mathlib's `CircleIntegrable` on the circle of center $0$ and radius $R$; the right-hand side is the sum of the series $\sum_j a_j\mathbf 1_{e_j=-1}$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, auxiliary lemma of the Lean formalization, used in the proof of Lemma 7.2 (Section 7.2). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ContourIdentity.lean#L169-L216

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

namespace SymBoolFunc

open Polynomial Finset

theorem circleIntegral_tsum_zpow {R : ℝ} (hR : 0 < R) {a : ℕ → ℂ} {e : ℕ → ℤ}
    (hs : Summable fun j ↦ ‖a j‖ * R ^ e j) :
    CircleIntegrable (fun z ↦ ∑' j, a j * z ^ e j) 0 R ∧
      (∮ z in C(0, R), ∑' j, a j * z ^ e j) =
        2 * Real.pi * Complex.I * ∑' j, if e j = -1 then a j else 0 := by sorry

end SymBoolFunc
