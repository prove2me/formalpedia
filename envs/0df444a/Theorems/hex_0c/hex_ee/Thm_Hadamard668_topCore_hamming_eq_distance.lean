-- Prove2me | Theorems.hex_0c.hex_ee.Thm_Hadamard668_topCore_hamming_eq_distance
-- name    : Hadamard668.topCore_hamming_eq_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:49:59.344463+00:00
-- url     : https://prove2.me/theorems/0cee51e2-6408-5daf-a4ed-d2274e055679
-- title:
--   Hadamard668: top Core hamming eq distance
-- statement:
--   The Hadamard668 construction uses the top Core hamming eq distance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L370-L412
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L370-L412

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.topCore_hamming_eq_distance {t a i : Nat}
    (ht : t < 4) (ha : a < 4) (hi : i < 166) :
    hammingInt (topRowList t) (coreRowList a i) =
      topCoreDistanceList t a i := by sorry
