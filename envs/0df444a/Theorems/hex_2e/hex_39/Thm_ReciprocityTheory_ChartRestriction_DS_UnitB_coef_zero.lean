-- Prove2me | Theorems.hex_2e.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_coef_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.UnitB.coef_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:57:39.518929+00:00
-- url     : https://prove2.me/theorems/2e39d48c-10c2-5c8d-8652-f86432867af1
-- title:
--   Unit B: coef zero
-- statement:
--   The Unit B construction uses the coef zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L83-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L83-L98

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

theorem ReciprocityTheory.ChartRestriction.DS.UnitB.coef_zero (dual : Bool) {x : Matrix (Fin n) (Fin n) ℂ} (hx : x ∈ UJset ε) {a : Fin n → ℂ}
    (h : ∀ ξ, ∑ c, wt dual ε ξ x c * a c = 0) : a = 0 := by sorry
