-- Prove2me | Theorems.hex_24.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_exists_highest_weight_lift_pi
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_highest_weight_lift_pi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:23:51.990033+00:00
-- url     : https://prove2.me/theorems/2483619f-e55b-545f-be1b-de632135c4a6
-- title:
--   Lem K: exists highest weight lift pi
-- statement:
--   The Lem K construction uses the exists highest weight lift pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsIrreducibleHighestWeightSubmodule.lean#L115-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsIrreducibleHighestWeightSubmodule.lean#L115-L162

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_7a.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerOrth
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_highest_weight_lift_pi (hU : IsKUnitary ε E) {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {B : Fin n → Fin n → Module.End ℂ Y} (f : (Fin n → D) →ₗ[ℂ] Y) {S : Submodule ℂ (Fin n → D)}
    (hfd : FiniteDimensional ℂ S) (hS : IsKStableSub ε (tensVd E) S)
    (hf : ∀ a b, ε a = ε b → ∀ x ∈ S, f (tensVd E a b x) = B a b (f x)) {x₀ : Fin n → D} (hx₀ : x₀ ∈ S)
    {μ : Fin n → ℝ} (hy : IsKHWVec ε B μ (f x₀)) :
    ∃ x ∈ S, IsKHWVec ε (tensVd E) μ x ∧ f x = f x₀ := by sorry
