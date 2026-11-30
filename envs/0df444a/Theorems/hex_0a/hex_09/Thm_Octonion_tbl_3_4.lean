-- Prove2me | Theorems.hex_0a.hex_09.Thm_Octonion_tbl_3_4
-- name    : Octonion.tbl_3_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:25:34.416451+00:00
-- url     : https://prove2.me/theorems/0a09feec-5bb7-4382-b6fd-359b2575ceb9
-- title:
--   Octonion: tbl 3 4
-- statement:
--   The Octonion construction uses the tbl 3 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionNucleus.lean#L41-L42
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionNucleus.lean#L41-L42

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_dc.hex_6a.Def_CompositionAlgebras_OctonionNucleus
set_option autoImplicit true
set_option maxHeartbeats 4000000
open Octonion

theorem Octonion.tbl_3_4 : mul (basisVec 3) (basisVec 4) = basisVec 6 := by sorry
