-- Prove2me | Theorems.hex_40.hex_12.Thm_Hadamard668_topDistanceList_eq_hamming
-- name    : Hadamard668.topDistanceList_eq_hamming
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:01:55.496495+00:00
-- url     : https://prove2.me/theorems/4012d8d6-53a6-41a7-b3d4-7e5a3f5733fc
-- title:
--   Hadamard668: top Distance List eq hamming
-- statement:
--   The Hadamard668 construction uses the top Distance List eq hamming property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean#L212-L217
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean#L212-L217

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668

theorem Hadamard668.topDistanceList_eq_hamming {t a q k : Nat}
    (hk : k < 166) :
    topDistanceList t a q k =
      hammingInt (topChunkList t q)
        (shiftList ((dirs668[a]!)[q]!) k ((bases668[a]!)[q]!)) := by sorry
