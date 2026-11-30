-- Prove2me | Theorems.hex_07.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sum_comm_2_3
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.sum_comm_2_3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:17.15429+00:00
-- url     : https://prove2.me/theorems/07f9594a-6b74-5c31-ba3c-02993bc8f175
-- title:
--   TRGap: sum comm 2 3
-- statement:
--   The TRGap construction uses the sum comm 2 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L128-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L128-L141

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.sum_comm_2_3 {M α β γ δ ζ : Type*} [AddCommMonoid M] [Fintype γ] [Fintype δ] [Fintype ζ]
    (s : Finset α) (t : Finset β) (F : α → β → γ → δ → ζ → M) :
    ∑ i ∈ s, ∑ a ∈ t, ∑ c, ∑ d, ∑ x, F i a c d x = ∑ c, ∑ d, ∑ x, ∑ i ∈ s, ∑ a ∈ t, F i a c d x := by sorry
