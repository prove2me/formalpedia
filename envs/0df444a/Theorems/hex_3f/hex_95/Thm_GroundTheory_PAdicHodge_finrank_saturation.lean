-- Prove2me | Theorems.hex_3f.hex_95.Thm_GroundTheory_PAdicHodge_finrank_saturation
-- name    : GroundTheory.PAdicHodge.finrank_saturation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:11.884896+00:00
-- url     : https://prove2.me/theorems/3f952400-4d8e-414d-90d1-58672fea6b39
-- title:
--   PAdic Hodge: finrank saturation
-- statement:
--   The PAdic Hodge construction uses the finrank saturation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L270-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L270-L271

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
variable (N)

theorem GroundTheory.PAdicHodge.finrank_saturation : finrank R (saturation N) = finrank R N := by sorry
