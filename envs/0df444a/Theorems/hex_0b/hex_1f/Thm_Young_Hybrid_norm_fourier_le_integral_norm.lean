-- Prove2me | Theorems.hex_0b.hex_1f.Thm_Young_Hybrid_norm_fourier_le_integral_norm
-- name    : Young.Hybrid.norm_fourier_le_integral_norm
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:18.895805+00:00
-- url     : https://prove2.me/theorems/0b1faf64-fd50-5151-befe-1d31d9fad90f
-- title:
--   The uniform norm of the Fourier transform of f is bounded by the L norm of f
-- statement:
--   The uniform norm of the Fourier transform of $f$ is bounded by the $L¹$ norm of $f$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Compat`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Compat.lean#L15-L21

import Mathlib

open scoped FourierTransform ContDiff
open MeasureTheory

theorem Young.Hybrid.norm_fourier_le_integral_norm {V E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : V → E) (w : V) : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ := by sorry
