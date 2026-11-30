-- Prove2me | Theorems.hex_29.hex_51.Thm_Hadamard668_topCoreDistance_334
-- name    : Hadamard668.topCoreDistance_334
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:50:40.4338+00:00
-- url     : https://prove2.me/theorems/2951d445-1a03-4c78-a169-f8073364f2e3
-- title:
--   Hadamard668: top Core Distance 334
-- statement:
--   The Hadamard668 construction uses the top Core Distance 334 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L414-L421
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L414-L421

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.topCoreDistance_334 {t a i : Nat}
    (ht : t < 4) (ha : a < 4) (hi : i < 166) :
    topCoreDistanceList t a i = 334 := by sorry
