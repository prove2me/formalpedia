-- Prove2me | Theorems.hex_37.hex_1d.Thm_Hadamard668_fin_sum_intDot
-- name    : Hadamard668.fin_sum_intDot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:41:56.245845+00:00
-- url     : https://prove2.me/theorems/371d34ad-a2fd-4e4c-ae78-118942ba2199
-- title:
--   Hadamard668: fin sum int Dot
-- statement:
--   The Hadamard668 construction uses the fin sum int Dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L111-L140
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L111-L140

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.fin_sum_intDot {xs ys : List ℤ} {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n) :
    (∑ i : Fin n, xs[i.1]! * ys[i.1]!) = intDot xs ys := by sorry
