-- Prove2me | Theorems.hex_1a.hex_80.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_map_pre_le
-- name    : DiscreteGroups.sglob.LConv.Comm.finrank_map_pre_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:16:51.828397+00:00
-- url     : https://prove2.me/theorems/1a80bed5-b08c-5280-a2c9-c25b80b09715
-- title:
--   Comm: finrank map pre le
-- statement:
--   The Comm construction uses the finrank map pre le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L160-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L160-L172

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

theorem DiscreteGroups.sglob.LConv.Comm.finrank_map_pre_le [FiniteDimensional ℂ V] (W : Submodule ℂ V) {ι : Type*}
    (a : ι → Module.End ℂ V) (h : ∀ i, ∀ v ∈ W, a i v ∈ W) :
    finrank ℂ ((Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range a))).map (pre W)) ≤
      finrank ℂ (Algebra.adjoin ℂ (Set.range (fun i => rs W (a i) (h i)))) := by sorry
