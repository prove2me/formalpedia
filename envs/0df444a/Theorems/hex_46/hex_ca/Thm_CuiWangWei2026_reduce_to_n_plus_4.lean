-- Prove2me | Theorems.hex_46.hex_ca.Thm_CuiWangWei2026_reduce_to_n_plus_4
-- name    : CuiWangWei2026.reduce_to_n_plus_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:17:45.490942+00:00
-- url     : https://prove2.me/theorems/46ca59a2-d490-5474-8bca-d46c940b478c
-- title:
--   Reduction to exactly n + 4 goods
-- statement:
--   If every monotone nonnegative instance with n agents and n + 4 goods admits a complete EFX allocation, then so does every such instance with m <= n + 4 goods.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Section 1, Why seven goods?

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem reduce_to_n_plus_4 (n : ℕ)
    (h4 : ∀ v : Valuations n (n + 4), IsMonotoneVal v → IsNonnegVal v → HasCompleteEFX v)
    (m : ℕ) (hm : m ≤ n + 4) (v : Valuations n m) (hv : IsMonotoneVal v)
    (hnn : IsNonnegVal v) : HasCompleteEFX v := by
  sorry

end CuiWangWei2026
