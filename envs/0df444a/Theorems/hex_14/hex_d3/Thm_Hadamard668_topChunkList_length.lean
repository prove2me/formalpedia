-- Prove2me | Theorems.hex_14.hex_d3.Thm_Hadamard668_topChunkList_length
-- name    : Hadamard668.topChunkList_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:22:13.833896+00:00
-- url     : https://prove2.me/theorems/14d35401-e31a-57a2-bcbc-0b4c04c4ae9c
-- title:
--   Hadamard668: top Chunk List length
-- statement:
--   The Hadamard668 construction uses the top Chunk List length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L14-L16
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L14-L16

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.topChunkList_length {t q : Nat} (ht : t < 4) (hq : q < 4) :
    (topChunkList t q).length = 166 := by sorry
