-- Prove2me | Theorems.hex_13.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaDual_hyps_inhabited_5404f1ffcb31
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaDual_hyps_inhabited_5404f1ffcb31
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:49:48.089047+00:00
-- url     : https://prove2.me/theorems/13fc1064-be0d-5794-80a3-d4211e71c4ec
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Successive Minima Dual hyps inhabited 5404f1ffcb31: P2 M Ground Theory Heights  Heights Hilbert Samuel Successive Minima Dual hyps inhabited 5404f1ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Successive Minima Dual hyps inhabited 5404f1ffcb31 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Successive Minima Dual hyps inhabited 5404f1ffcb31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsArith.lean#L780-L788
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsArith.lean#L780-L788

import Mathlib
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_db.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHost
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_29.hex_02.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqZeroOfSecTraceMulEqZero
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHSRes
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_00.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMDefs
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Theorems.hex_c0.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Inter_DegreeGeneric_hyps_inhabited_36d80aab7c4b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
set_option linter.unusedSectionVars false
attribute [instance] HSMBlockDatum.meas HSMBlockDatum.borel
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaDual_hyps_inhabited_5404f1ffcb31 :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) y ∧
      fsLine1.a = (fun _ => ((1 : ℕ) : ℤ)) ∧ IsSemipositiveRel ⊥ (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) fsLine1 ∧
      IsConjInvariantH fsLine1 ∧ (∀ _sg : ℚ →+* ℂ, (0 : ℝ) < 1) ∧
      (∀ z ∈ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y), ∃! sg : ℚ →+* ℂ, LiesOver (ι := GlobalTheory (Fin 2)) y sg z) ∧
      ∀ z ∈ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y), ∀ sg : ℚ →+* ℂ, LiesOver (ι := GlobalTheory (Fin 2)) y sg z →
        ∀ μ : Ix (Fin 2) →₀ ℕ, (∀ k, ∑ i, μ ⟨k, i⟩ = 1) → ‖∏ p, z p ^ μ p‖ ≤ 1 * fsLine1.h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SuccessiveMinimaDual».«hyps_inhabited» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaDual_hyps_inhabited_5404f1ffcb31
