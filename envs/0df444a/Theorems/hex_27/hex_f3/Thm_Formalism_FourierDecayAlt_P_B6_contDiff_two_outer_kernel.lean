-- Prove2me | Theorems.hex_27.hex_f3.Thm_Formalism_FourierDecayAlt_P_B6_contDiff_two_outer_kernel
-- name    : Formalism.FourierDecayAlt.P.B6.contDiff_two_outer_kernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T16:01:10.607311+00:00
-- url     : https://prove2.me/theorems/27f3778f-45cc-4aec-b04f-d2c37c6ede37
-- title:
--   B6: cont Diff two outer kernel
-- statement:
--   The B6 construction uses the cont Diff two outer kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormDiagonalEntryDilationGeneratorLeOne.lean#L1753-L1787
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormDiagonalEntryDilationGeneratorLeOne.lean#L1753-L1787

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.B6.contDiff_two_outer_kernel {W : ℝ → ℝ} (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) (hWs : tsupport W ⊆ Set.Ioo (1 / 2) 2)
    (ρ : ℝ) (q : ℕ → ℕ → ℝ → ℝ → ℂ)
    (hx : ∀ m < 2, ∀ l ≤ 2, ∀ x > 0, ∀ y > 0,
      HasDerivAt (fun x' => q m l x' y) (((-(ρ / x) : ℝ) : ℂ) * q (m + 1) l x y) x)
    (hc : ∀ m ≤ 2, ∀ l ≤ 2, ContinuousOn (fun t : ℝ × ℝ => q m l t.1 t.2) Quad) (y : ℝ) :
    ContDiff ℝ 2 (fun x => regularised_kernel_product ρ W q x y) ∧
      ∀ x, regularised_kernel_product ρ W q x y - iteratedDeriv 2 (fun x' => regularised_kernel_product ρ W q x' y) x =
        ∑ m ∈ Finset.range 3, ∑ l ∈ Finset.range 3, ((gam ρ W m x * gam ρ W l y : ℝ) : ℂ) * q m l x y := by sorry
