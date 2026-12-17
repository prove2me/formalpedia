-- Prove2me | Theorems.hex_47.hex_dc.Thm_Young_Hybrid_exists_bound_iteratedFDeriv_of_hasCompactSupport
-- name    : Young.Hybrid.exists_bound_iteratedFDeriv_of_hasCompactSupport
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:19.256483+00:00
-- url     : https://prove2.me/theorems/47dc92db-2365-5a8a-88fe-4b1c25d2cf1d
-- title:
--   A smooth compactly supported function has uniformly bounded derivatives up to order N
-- statement:
--   A smooth compactly supported function has uniformly bounded derivatives up to order $N$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Compat`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Compat.lean#L23-L35

import Mathlib

open scoped FourierTransform ContDiff
open MeasureTheory

theorem Young.Hybrid.exists_bound_iteratedFDeriv_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by sorry
