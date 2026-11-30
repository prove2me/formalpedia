-- Prove2me | Theorems.hex_3a.hex_68.Thm_GroundTheory_PAdicHodge_eq_of_le_of_finrank_eq
-- name    : GroundTheory.PAdicHodge.eq_of_le_of_finrank_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:08.103981+00:00
-- url     : https://prove2.me/theorems/3a683674-afce-43b7-8f69-80d07327eea7
-- title:
--   PAdic Hodge: eq of le of finrank eq
-- statement:
--   The PAdic Hodge construction uses the eq of le of finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L273-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L273-L299

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N N₁ N₂ : Submodule R M}

theorem GroundTheory.PAdicHodge.eq_of_le_of_finrank_eq [Module.Finite R M] [IsTorsionFree R (M ⧸ N)] {N' : Submodule R M}
    (hle : N ≤ N') (hrank : finrank R N = finrank R N') : N = N' := by sorry
