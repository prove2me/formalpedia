-- Prove2me | Theorems.hex_20.hex_94.Thm_NullConeGravity_area_weighted_capped_clock_floor
-- name    : NullConeGravity.area_weighted_capped_clock_floor
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T21:58:09.18186+00:00
-- url     : https://prove2.me/theorems/2094edda-2193-59fd-886d-813448b4603c
-- title:
--   Classical area-weighted clock floor on an expanding capped cone
-- statement:
--   Use a finite nonzero angular measure on a capped expanding cone with cutoff $\epsilon\leq1$. The corner radius is positive and the generator data satisfy the scalar focusing and affine-coordinate equations in Eq. (3.26). Assume that the corner radius, its square and the radius-weighted normalized clock reading are integrable. Then the average in Eq. (3.28) is at least $(1-\epsilon)\sqrt{\mathscr A/\mu(S)}$. With the solid angle normalization $\mu(S)=4\pi$, this is the lower bound in footnote 8.
-- source:
--   Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eqs. (3.26)–(3.28) and footnote 8. https://arxiv.org/html/2611.34924v1#S3.E28

import Theorems.hex_0c.hex_7a.Thm_XerothNullConeClock_capped_clock_from_focusing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set

theorem NullConeGravity.area_weighted_capped_clock_floor
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real univ) (ε : ℝ) (hε : ε ≤ 1)
    (R : Y → ℝ) (p Q u : Y → ℝ → ℝ) (hR : ∀ y, 0 < R y)
    (hp : ∀ y v, v ∈ Icc ε 1 → 0 < p y v)
    (hQ : ∀ y, ContinuousOn (Q y) (Icc ε 1))
    (hQ₀ : ∀ y v, v ∈ Icc ε 1 → 0 ≤ Q y v)
    (hd : ∀ y v, v ∈ Icc ε 1 → HasDerivAt (fun w => Real.log (p y w)) (-Q y v) v)
    (hu : ∀ y v, v ∈ Icc ε 1 → HasDerivAt (u y) (R y / p y v) v)
    (hRint : Integrable R μ)
    (hAint : Integrable (fun y => R y ^ 2) μ)
    (hUint : Integrable (fun y => R y * (p y ε * (u y 1 - u y ε))) μ) :
    (1 - ε) * Real.sqrt ((∫ y, R y ^ 2 ∂μ) / μ.real univ) ≤
      (∫ y, R y * (p y ε * (u y 1 - u y ε)) ∂μ) / (∫ y, R y ∂μ) := by sorry
