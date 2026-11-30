-- Prove2me | Theorems.hex_30.hex_89.Thm_PI_UnitaryGroupMassFormula_MeasWCore_continuous_HA_iff
-- name    : PI.UnitaryGroupMassFormula.MeasWCore.continuous_HA_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:31:15.010425+00:00
-- url     : https://prove2.me/theorems/3089fdaf-1ea8-43be-a03d-049a8205a849
-- title:
--   Meas WCore: continuous HA iff
-- statement:
--   The Meas WCore construction uses the continuous HA iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ContinuousHAIff.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ContinuousHAIff.lean#L134-L141

import Mathlib
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Definitions.hex_70.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField MeasureTheory Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)

theorem PI.UnitaryGroupMassFormula.MeasWCore.continuous_HA_iff {R X : Type} [CommRing R] [Algebra F R] [TopologicalSpace R]
    [TopologicalSpace X] {f : X → HA R σ J} :
    Continuous f ↔ Continuous (fun x => Units.val (HA.mat R σ J (f x))) ∧
      Continuous (fun x => Units.val (HA.mat R σ J (f x))⁻¹) := by sorry
