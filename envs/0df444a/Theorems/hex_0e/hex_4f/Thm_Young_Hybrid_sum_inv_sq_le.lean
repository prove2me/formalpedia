-- Prove2me | Theorems.hex_0e.hex_4f.Thm_Young_Hybrid_sum_inv_sq_le
-- name    : Young.Hybrid.sum_inv_sq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:19.940345+00:00
-- url     : https://prove2.me/theorems/0e4f6455-7e95-5569-9303-e7c7f7e3040a
-- title:
--   Sum _{j < n} 1/(R + j)^2 <= 1/R^2 + 1/R
-- statement:
--   $\sum _{j < n} 1/(R + j)^2 \le  1/R^2 + 1/R$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L362-L383

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_inv_sq_le {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (R + j) ^ 2 ≤ 1 / R ^ 2 + 1 / R := by sorry
