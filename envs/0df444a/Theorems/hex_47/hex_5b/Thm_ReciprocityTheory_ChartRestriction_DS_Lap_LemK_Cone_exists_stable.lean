-- Prove2me | Theorems.hex_47.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_exists_stable
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.exists_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:34:33.889081+00:00
-- url     : https://prove2.me/theorems/475b35d7-7d66-5847-a507-22f25ddb1f72
-- title:
--   Cone: exists stable
-- statement:
--   The Cone construction uses the exists stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IsKRelationCompactWordAction.lean#L99-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IsKRelationCompactWordAction.lean#L99-L124

import Definitions.hex_ec.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SACommSES
import Definitions.hex_ec.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeVectorExists
import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
  {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.exists_stable (hV : IsKStableSub ε E V) (EM : Fin n → Fin n → Module.End ℂ MM) (φ : MM)
    (ℓ : V →ₗ[ℂ] ℂ) (W0 : Submodule ℂ (KS (n := n) V)) (hW0 : IsKStableSub ε (compactWordAction ε E V hV) W0)
    (hθ : ∀ x ∈ W0, sθ V EM φ ℓ x = 0) :
    ∃ W : Submodule ℂ (KS (n := n) V), W0 ≤ W ∧ IsKStableSub ε (sA ε E V hV) W ∧
      ∀ x ∈ W, sθ V EM φ ℓ x = 0 := by sorry
