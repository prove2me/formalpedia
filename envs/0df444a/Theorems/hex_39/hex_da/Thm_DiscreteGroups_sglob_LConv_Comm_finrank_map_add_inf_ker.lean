-- Prove2me | Theorems.hex_39.hex_da.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_map_add_inf_ker
-- name    : DiscreteGroups.sglob.LConv.Comm.finrank_map_add_inf_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:16:48.02764+00:00
-- url     : https://prove2.me/theorems/39da09a4-d8dc-5eb6-8519-acd90d197cff
-- title:
--   Comm: finrank map add inf ker
-- statement:
--   The Comm construction uses the finrank map add inf ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L17-L46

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
variable {K M N N' : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N']

theorem DiscreteGroups.sglob.LConv.Comm.finrank_map_add_inf_ker (P : Submodule K M) (f : M →ₗ[K] N) :
    finrank K (P.map f) + finrank K (P ⊓ LinearMap.ker f : Submodule K M) = finrank K P := by sorry
