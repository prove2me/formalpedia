-- Prove2me | Theorems.hex_2d.hex_4f.Thm_GlobalTheory_MomentStep_lintegral_le_of_le_sum
-- name    : GlobalTheory.MomentStep.lintegral_le_of_le_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:56:54.58425+00:00
-- url     : https://prove2.me/theorems/2d4f60b6-f740-541d-9d77-57d8d463a620
-- title:
--   Moment Step: lintegral le of le sum
-- statement:
--   The Moment Step construction uses the lintegral le of le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupCayleyMoment.lean#L24-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupCayleyMoment.lean#L24-L47

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlProjectionLevelSumSqLeStatement
import Definitions.hex_4a.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentGrowthStatement
import Definitions.hex_97.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCayleyWeightedStatement
import Definitions.hex_51.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyEndomorphismsModularStatement
import Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimateStatement
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorBesselTransferStatement
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNormSqHermTranslatesOrthonormalStatement
import Definitions.hex_a7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecompositionStatement
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_79.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRep
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_e0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupCayleyMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.MomentStep

theorem GlobalTheory.MomentStep.lintegral_le_of_le_sum {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (ν : Measure Ω) (f : Ω → ℝ)
    (g : ι → ι → Ω → ℝ) (C : ℝ) (N : ι → ι → ℝ) (hC : 0 ≤ C) (hg0 : ∀ d s x, 0 ≤ g d s x)
    (hm : ∀ d s, AEMeasurable (g d s) ν) (hpt : ∀ᵐ x ∂ν, f x ≤ C * ∑ d, ∑ s, g d s x)
    (hN : ∀ d s, 0 ≤ N d s) (hint : ∀ d s, ∫⁻ x, ENNReal.ofReal (g d s x) ∂ν ≤ ENNReal.ofReal (N d s)) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal (C * ∑ d, ∑ s, N d s) := by sorry
