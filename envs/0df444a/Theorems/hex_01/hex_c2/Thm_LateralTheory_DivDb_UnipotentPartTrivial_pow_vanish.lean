-- Prove2me | Theorems.hex_01.hex_c2.Thm_LateralTheory_DivDb_UnipotentPartTrivial_pow_vanish
-- name    : LateralTheory.DivDb.UnipotentPartTrivial.pow_vanish
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:29.326672+00:00
-- url     : https://prove2.me/theorems/01c2c679-d3af-572c-9527-106afd627bdd
-- title:
--   Unipotent Part Trivial: pow vanish
-- statement:
--   The Unipotent Part Trivial construction uses the pow vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnipotentPartTrivial.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnipotentPartTrivial.lean#L7-L10

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_10.hex_56.Def_Development_EtaleCohomology_DivisorCycles_UnipotentPartTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnipotentPartTrivial
open LateralTheory.DivDb

theorem LateralTheory.DivDb.UnipotentPartTrivial.pow_vanish {C : Type} [Field C] {N : ℕ} (E : Mat C N) (h : E * E = 0) (k : ℕ) (hk : 2 ≤ k) :
    E ^ k = 0 := by sorry
