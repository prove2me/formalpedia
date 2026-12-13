-- Prove2me | Theorems.hex_31.hex_98.Thm_Ragel2026DetRank_rank_eq_card_of_card_le_two
-- name    : Ragel2026DetRank.rank_eq_card_of_card_le_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:22.963584+00:00
-- url     : https://prove2.me/theorems/31989f33-bcca-5c97-a79a-283ebb9e759c
-- title:
--   d(S) = |S| when |S| <= 2
-- statement:
--   If |S| <= 2 and the vectors w_r, r in S, are nonzero and pairwise distinct, then d(S) = |S|.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 2, case |S| <= 2

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem rank_eq_card_of_card_le_two {n : ℕ} (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n))
    (hinj : Set.InjOn w S) (h0 : ∀ r ∈ S, w r ≠ 0) (hS : S.card ≤ 2) :
    (rowsOn w S).rank = S.card := by
  sorry

end Ragel2026DetRank
