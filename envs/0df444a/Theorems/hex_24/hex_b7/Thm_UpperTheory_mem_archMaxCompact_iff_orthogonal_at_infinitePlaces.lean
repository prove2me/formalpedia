-- Prove2me | Theorems.hex_24.hex_b7.Thm_UpperTheory_mem_archMaxCompact_iff_orthogonal_at_infinitePlaces
-- name    : UpperTheory.mem_archMaxCompact_iff_orthogonal_at_infinitePlaces
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:04:21.579641+00:00
-- url     : https://prove2.me/theorems/24b78f3f-0522-5d29-8273-de07ddc738af
-- title:
--   Upper Theory: mem arch Max Compact iff orthogonal at infinite Places
-- statement:
--   The Upper Theory construction uses the mem arch Max Compact iff orthogonal at infinite Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/MemArchMaxCompactIffOrthogonalAtInfinitePlaces.lean#L44-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/MemArchMaxCompactIffOrthogonalAtInfinitePlaces.lean#L44-L77

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_6c.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MemArchMaxCompactIffOrthogonalAtInfinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb

theorem UpperTheory.mem_archMaxCompact_iff_orthogonal_at_infinitePlaces :
    UpperTheory.V.Fb.CptIff := by sorry
