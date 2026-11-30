-- Prove2me | Theorems.hex_42.hex_8f.Thm_DiscreteGroups_sglob_LConv_Comm_exists_post
-- name    : DiscreteGroups.sglob.LConv.Comm.exists_post
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:31.674948+00:00
-- url     : https://prove2.me/theorems/428f514f-0d72-5d6b-87d1-5970e20ab1da
-- title:
--   Comm: exists post
-- statement:
--   The Comm construction uses the exists post property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L125-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L125-L152

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem DiscreteGroups.sglob.LConv.Comm.exists_post (W : Submodule ℂ V) {ι : Type*} (a : ι → Module.End ℂ V)
    (h : ∀ i, ∀ v ∈ W, a i v ∈ W) {x : Module.End ℂ V}
    (hx : x ∈ Algebra.adjoin ℂ (Set.range a)) :
    ∃ y ∈ Algebra.adjoin ℂ (Set.range (fun i => rs W (a i) (h i))), post W y = pre W x := by sorry
