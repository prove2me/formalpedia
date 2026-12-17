-- Prove2me | Theorems.hex_0a.hex_b7.Thm_Young_Hybrid_exp_neg_sq_mul_pow_le
-- name    : Young.Hybrid.exp_neg_sq_mul_pow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:09.993928+00:00
-- url     : https://prove2.me/theorems/0ab7a9f2-abe9-54a8-a2ae-96f833ad5085
-- title:
--   E^{-y^2/4} (1 + |y|)^n <= n! e^2
-- statement:
--   $e^{-y^2/4} (1 + |y|)^n \le  n! e^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussShift.lean#L49-L66

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open MeasureTheory Set Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.exp_neg_sq_mul_pow_le (n : ℕ) (y : ℝ) :
    Real.exp (-(y ^ 2) / 4) * (1 + |y|) ^ n ≤ n.factorial * Real.exp 2 := by sorry
