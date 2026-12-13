-- Prove2me | Theorems.hex_21.hex_9a.Thm_Ragel2026DetRank_rank_partialId
-- name    : Ragel2026DetRank.rank_partialId
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:04.032926+00:00
-- url     : https://prove2.me/theorems/219a3e3a-2d0f-5bb4-b5ab-a56a89fd5611
-- title:
--   The matrix M_k has rank k
-- statement:
--   For k <= n the diagonal matrix with k leading ones has rank k.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 1

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem rank_partialId {n : ℕ} {k : ℕ} (hk : k ≤ n) : (partialId n k).rank = k := by
  sorry

end Ragel2026DetRank
