-- Prove2me | Theorems.hex_31.hex_c8.Thm_GroundTheory_PAdicHodge_isCompl_ker_range_of_comp_eq_id
-- name    : GroundTheory.PAdicHodge.isCompl_ker_range_of_comp_eq_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:10:54.969842+00:00
-- url     : https://prove2.me/theorems/31c8e4c9-dfa7-44b8-af6c-0298b2e49a8f
-- title:
--   PAdic Hodge: is Compl ker range of comp eq id
-- statement:
--   The PAdic Hodge construction uses the is Compl ker range of comp eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L132-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L132-L143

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
variable {R : Type*} [CommRing R]
variable {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

theorem GroundTheory.PAdicHodge.isCompl_ker_range_of_comp_eq_id (g : M →ₗ[R] P) (l : P →ₗ[R] M)
    (hl : g ∘ₗ l = LinearMap.id) : IsCompl (LinearMap.ker g) (LinearMap.range l) := by sorry
