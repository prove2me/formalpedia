-- Prove2me | Theorems.hex_19.hex_94.Thm_DiscreteGroups_sglob_LConv_Comm_injective_bound
-- name    : DiscreteGroups.sglob.LConv.Comm.injective_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:20:36.224964+00:00
-- url     : https://prove2.me/theorems/1994be46-83d5-57f2-a837-4efd79ce1c46
-- title:
--   Comm: injective bound
-- statement:
--   The Comm construction uses the injective bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L76-L86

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

theorem DiscreteGroups.sglob.LConv.Comm.injective_bound (P : Submodule K M) (f : M →ₗ[K] N) [FiniteDimensional K N]
    (h : ∀ x ∈ P, f x = 0 → x = 0) : finrank K P ≤ finrank K N := by sorry
