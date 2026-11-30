-- Prove2me | Theorems.hex_35.hex_64.Thm_Hadamard668_top_shift_distance_eq_lookup
-- name    : Hadamard668.top_shift_distance_eq_lookup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:44:53.146416+00:00
-- url     : https://prove2.me/theorems/3564ba87-b87d-42b3-9a7e-64ca8f1d2b4b
-- title:
--   Hadamard668: top shift distance eq lookup
-- statement:
--   The Hadamard668 construction uses the top shift distance eq lookup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L255-L267
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L255-L267

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.top_shift_distance_eq_lookup {t a q i : Nat}
    (ht : t < 4) (ha : a < 4) (hq : q < 4) (hi : i < 166) :
    hammingInt (topChunkList t q)
        (shiftList (directionBit a q) i (baseBlockList a q)) =
      topLookupList t a q i := by sorry
