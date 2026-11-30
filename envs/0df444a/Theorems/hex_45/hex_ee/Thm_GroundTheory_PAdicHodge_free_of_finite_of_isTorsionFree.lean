-- Prove2me | Theorems.hex_45.hex_ee.Thm_GroundTheory_PAdicHodge_free_of_finite_of_isTorsionFree
-- name    : GroundTheory.PAdicHodge.free_of_finite_of_isTorsionFree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:14:26.710843+00:00
-- url     : https://prove2.me/theorems/45eee2b1-b4e4-59f2-989e-3ffa92e1d6e2
-- title:
--   PAdic Hodge: free of finite of is Torsion Free
-- statement:
--   The PAdic Hodge construction uses the free of finite of is Torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L113-L116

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
variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem GroundTheory.PAdicHodge.free_of_finite_of_isTorsionFree [Module.Finite R M] [IsTorsionFree R M] :
    Module.Free R M := by sorry
