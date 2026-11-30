-- Prove2me | Theorems.hex_43.hex_31.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_sub_le_sq
-- name    : DiscreteGroups.sglob.LConv.Comm.finrank_sub_le_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:16:45.840225+00:00
-- url     : https://prove2.me/theorems/4331c74b-5104-565a-9af5-123316a49765
-- title:
--   Comm: finrank sub le sq
-- statement:
--   The Comm construction uses the finrank sub le sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L188-L191

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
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

theorem DiscreteGroups.sglob.LConv.Comm.finrank_sub_le_sq [FiniteDimensional ℂ V] (S : Subalgebra ℂ (Module.End ℂ V)) :
    finrank ℂ S ≤ finrank ℂ V * finrank ℂ V := by sorry
