-- Prove2me | Theorems.hex_34.hex_fd.Thm_Young_Hybrid_tendsto_integral_inv_line
-- name    : Young.Hybrid.tendsto_integral_inv_line
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:33.779164+00:00
-- url     : https://prove2.me/theorems/34fdada1-bb02-517a-b6b6-470ae3ad5b71
-- title:
--   Int _{-T}^{T} dy/(beta + i(y - y0)) -> pi sign beta
-- statement:
--   $\int _{-T}^{T} dy/(\beta  + i(y - y_0)) \to  \pi  sign \beta $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ContourShift`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ContourShift.lean#L97-L127

import Mathlib

open MeasureTheory Set Complex Filter Topology intervalIntegral

theorem Young.Hybrid.tendsto_integral_inv_line {β : ℝ} (hβ : β ≠ 0) (y₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ y in -T..T, 1 / ((β : ℂ) + ((y - y₀ : ℝ) : ℂ) * I)) atTop
      (𝓝 (((if 0 < β then Real.pi else -Real.pi : ℝ)) : ℂ)) := by sorry
