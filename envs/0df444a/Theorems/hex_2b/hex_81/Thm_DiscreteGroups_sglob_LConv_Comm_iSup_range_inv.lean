-- Prove2me | Theorems.hex_2b.hex_81.Thm_DiscreteGroups_sglob_LConv_Comm_iSup_range_inv
-- name    : DiscreteGroups.sglob.LConv.Comm.iSup_range_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:17:05.64394+00:00
-- url     : https://prove2.me/theorems/2b819c2c-84a4-52f8-977b-7d6d72a60398
-- title:
--   Comm: i Sup range inv
-- statement:
--   The Comm construction uses the i Sup range inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L215-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L215-L228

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

theorem DiscreteGroups.sglob.LConv.Comm.iSup_range_inv {ι : Type*} (s : Finset ι) (b : ι → Module.End ℂ V) (x : Module.End ℂ V)
    (hx : ∀ i, x * b i = b i * x) :
    ∀ v ∈ (⨆ i ∈ s, LinearMap.range (b i)), x v ∈ (⨆ i ∈ s, LinearMap.range (b i)) := by sorry
