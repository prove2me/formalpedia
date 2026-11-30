-- Prove2me | Theorems.hex_37.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_vec_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.UnitB.vec_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:56:52.517129+00:00
-- url     : https://prove2.me/theorems/3703cb75-4375-5848-9f30-c0edd4d5a6dd
-- title:
--   Unit B: vec zero
-- statement:
--   The Unit B construction uses the vec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L76-L81

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.UnitB.vec_zero {x : Matrix (Fin n) (Fin n) ℂ} (hx : x ∈ UJset ε) {b : Fin n → ℂ}
    (h : ∀ ξ, ∑ c, x ξ c * b c = 0) : b = 0 := by sorry
