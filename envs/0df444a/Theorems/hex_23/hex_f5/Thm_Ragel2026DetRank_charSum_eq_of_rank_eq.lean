-- Prove2me | Theorems.hex_23.hex_f5.Thm_Ragel2026DetRank_charSum_eq_of_rank_eq
-- name    : Ragel2026DetRank.charSum_eq_of_rank_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:40.913666+00:00
-- url     : https://prove2.me/theorems/23f591c6-6499-550c-b12a-b93a7e26bf0b
-- title:
--   The character sum depends only on the rank
-- statement:
--   If U and U' have the same rank over F_2 then their normalized character sums over GL_n(F_2) are equal.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 1, first paragraph

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem charSum_eq_of_rank_eq {n : ℕ} (U U' : Matrix (Fin n) (Fin n) (ZMod 2)) (h : U.rank = U'.rank) :
    charSum U = charSum U' := by
  sorry

end Ragel2026DetRank
