-- Prove2me | Theorems.hex_29.hex_4b.Thm_HardyCarlemanHilbertOpial_partial_sum_right_sq_identity
-- name    : HardyCarlemanHilbertOpial.partial_sum_right_sq_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:39:10.945417+00:00
-- url     : https://prove2.me/theorems/294bbe7d-32d6-5f48-8c74-7a47aaf1d953
-- title:
--   Partial sum right sq identity: Exact telescoping identity for partial sums `G_k = ∑_{j=1}^k g_j`:
-- statement:
--   Exact telescoping identity for partial sums `G_k = ∑_{j=1}^k g_j`:
--       `2 * ∑_{k=1}^N G_k * g_k = G_N^2 + ∑_{k=1}^N g_k^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.partial_sum_right_sq_identity` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L961-L970

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.partial_sum_right_sq_identity (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g k * g k) N = (sum1 g N) ^ 2 + sum1 (fun k => g k ^ 2) N := by sorry
