-- Prove2me | Theorems.hex_34.hex_4f.Thm_Ragel2026DetRank_term_le_of_three_le
-- name    : Ragel2026DetRank.term_le_of_three_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:36.444872+00:00
-- url     : https://prove2.me/theorems/344fb5e4-14a2-5920-84c7-de5225d11204
-- title:
--   Terms with |S| >= 3 are at most 1/D_3
-- statement:
--   For n >= 3, if |S| >= 3 and the vectors w_r, r in S, are nonzero and pairwise distinct, then (-1)^{|S| + d(S)} / D_{d(S)} <= 1/D_3.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 2, cases |S| = 3 and |S| >= 4

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem term_le_of_three_le {n : ℕ} (hn : 3 ≤ n) (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n))
    (hinj : Set.InjOn w S) (h0 : ∀ r ∈ S, w r ≠ 0) (hS : 3 ≤ S.card) :
    (-1) ^ (S.card + (rowsOn w S).rank) / D n (rowsOn w S).rank ≤ 1 / D n 3 := by
  sorry

end Ragel2026DetRank
