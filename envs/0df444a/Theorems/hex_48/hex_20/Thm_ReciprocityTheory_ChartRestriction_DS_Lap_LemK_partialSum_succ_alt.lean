-- Prove2me | Theorems.hex_48.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_succ_alt
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.partialSum_succ_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:49:12.102555+00:00
-- url     : https://prove2.me/theorems/482026f8-805b-5e2b-a574-ae251d206879
-- title:
--   Lem K: partial Sum succ alt
-- statement:
--   The Lem K construction uses the partial Sum succ alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L433-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L433-L504

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.partialSum_succ_alt (hU : IsKUnitary ε E) {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {B : Fin n → Fin n → Module.End ℂ Y} (g : (Fin n → D) →ₗ[ℂ] Y) {S : Submodule ℂ (Fin n → D)}
    (hfd : FiniteDimensional ℂ S) (hS : IsKStableSub ε (tensV E) S)
    (hg : ∀ a b, ε a = ε b → ∀ x ∈ S, g (tensV E a b x) = B a b (g x))
    {x₀ : Fin n → D} (hx₀ : x₀ ∈ S) {μ : Fin n → ℝ} (hy : IsKHWVec ε B μ (g x₀)) :
    ∃ x ∈ S, IsKHWVec ε (tensV E) μ x ∧ g x = g x₀ := by sorry
