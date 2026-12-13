-- Prove2me | Theorems.hex_17.hex_38.Thm_Ragel2026DetRank_tensorRank_det
-- name    : Ragel2026DetRank.tensorRank_det
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:34.472416+00:00
-- url     : https://prove2.me/theorems/1738a0f8-e583-561e-a9ba-3d37002b2090
-- title:
--   Theorem 3 (determinant): Trank over F_2 of det_n is 2^n - n
-- statement:
--   For every n >= 1 the tensor rank of the n x n determinant tensor over F_2 is exactly 2^n - n.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Theorem 3

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem tensorRank_det {n : ℕ} (hn : 1 ≤ n) : tensorRank (detTensor (ZMod 2) n) = 2 ^ n - n := by
  sorry

end Ragel2026DetRank
