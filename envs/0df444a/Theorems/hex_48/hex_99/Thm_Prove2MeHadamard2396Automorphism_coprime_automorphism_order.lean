-- Prove2me | Theorems.hex_48.hex_99.Thm_Prove2MeHadamard2396Automorphism_coprime_automorphism_order
-- name    : Prove2MeHadamard2396Automorphism.coprime_automorphism_order
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:38:53.99848+00:00
-- url     : https://prove2.me/theorems/489902bf-4a63-5eb7-b8de-f3db1c8b815c
-- title:
--   No factor 479 in the signed row-and-column automorphism group
-- statement:
--   For any sign matrix with 2396 rows and columns and pairwise orthogonal distinct rows, the cardinality of the set of pairs of signed row and column permutations that preserve it is coprime to 479. [Original source](https://arxiv.org/html/2610.27175v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hadamard-2396/AUTOMORPHISMS.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hadamard-2396/README.md)
-- source:
--   Egan–Kotsireas–London–Ó Catháin, frontier Table 5, order 2396 automorphism obstruction, https://arxiv.org/html/2610.27175v2

import Definitions.hex_b6.hex_56.Def_Prove2MeHadamard2396Automorphism

open Prove2MeHadamard2396Automorphism

open scoped BigOperators

theorem Prove2MeHadamard2396Automorphism.coprime_automorphism_order (H : Fin 2396 → Fin 2396 → Bool) (hH : Hadamard H) :
    Nat.Coprime (Set.ncard {a : SignedAction 2396 | Preserves H a}) 479 := by sorry
