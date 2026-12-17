-- Prove2me | Theorems.hex_36.hex_06.Thm_Young_Hybrid_integral_norm_le_of_support
-- name    : Young.Hybrid.integral_norm_le_of_support
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:39.728415+00:00
-- url     : https://prove2.me/theorems/36060dec-aa6a-5e25-acba-824244dd9776
-- title:
--   If |g| <= B on a set S of finite measure and g = 0 off S, then int |g| <= vol(S) B
-- statement:
--   If $\|g\| \le  B$ on a set $S$ of finite measure and $g = 0$ off $S$, then $\int  \|g\| \le  vol(S) B$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L102-L117

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.integral_norm_le_of_support {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} {S : Set ℂ}
    (hS : MeasurableSet S) (hSf : volume S < ⊤) {B : ℝ}
    (hgB : ∀ v, ‖g v‖ ≤ B) (hg0 : ∀ v, v ∉ S → g v = 0) :
    ∫ v, ‖g v‖ ≤ volume.real S * B := by sorry
