-- Prove2me | Theorems.hex_0c.hex_60.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_map_le_of_ker
-- name    : DiscreteGroups.sglob.LConv.Comm.finrank_map_le_of_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:34.487288+00:00
-- url     : https://prove2.me/theorems/0c60cd4e-c65f-5666-98c6-ab69b5dcb74c
-- title:
--   Comm: finrank map le of ker
-- statement:
--   The Comm construction uses the finrank map le of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L48-L58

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

theorem DiscreteGroups.sglob.LConv.Comm.finrank_map_le_of_ker (P : Submodule K M) (f : M →ₗ[K] N) (g : M →ₗ[K] N')
    (h : ∀ x ∈ P, g x = 0 → f x = 0) : finrank K (P.map f) ≤ finrank K (P.map g) := by sorry
