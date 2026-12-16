-- Prove2me | Theorems.hex_2f.hex_02.Thm_CuiWangWei2026_lb_identity
-- name    : CuiWangWei2026.lb_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:54.880428+00:00
-- url     : https://prove2.me/theorems/2f02cb35-69b0-5f44-ae0a-ccc7113d6bc3
-- title:
--   Lower-bound arithmetic: (k - t)(t + 1) = floor((k + 1)^2 / 4)
-- statement:
--   With t = floor(k/2), (k - t)(t + 1) = floor((k + 1)^2 / 4) for every natural number k.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Proof of Theorem 5.1

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem lb_identity (k : ℕ) : (k - k / 2) * (k / 2 + 1) = (k + 1) ^ 2 / 4 := by
  sorry

end CuiWangWei2026
