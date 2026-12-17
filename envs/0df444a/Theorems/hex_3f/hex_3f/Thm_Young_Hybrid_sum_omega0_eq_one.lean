-- Prove2me | Theorems.hex_3f.hex_3f.Thm_Young_Hybrid_sum_omega0_eq_one
-- name    : Young.Hybrid.sum_omega0_eq_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:49.15819+00:00
-- url     : https://prove2.me/theorems/3f3fe437-8e42-554d-8a1e-f1843ca3cb26
-- title:
--   The dyadic partition of unity
-- statement:
--   **The dyadic partition of unity**: $\sum _{j \le  J+1} ω_0(2x/2^j) = 1$ for $1/2 \le  x \le  2^J$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DyadicPartition`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DyadicPartition.lean#L58-L73

import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open Finset
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_omega0_eq_one {x : ℝ} (hx : 1 / 2 ≤ x) {J : ℕ} (hJ : x ≤ 2 ^ J) :
    ∑ j ∈ range (J + 2), omega0 (2 * x / 2 ^ j) = 1 := by sorry
