-- Prove2me | Theorems.hex_19.hex_e2.Thm_Nemytskii_aestronglyMeasurable_fderiv_apply
-- name    : Nemytskii.aestronglyMeasurable_fderiv_apply
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-17T22:01:53.449432+00:00
-- url     : https://prove2.me/theorems/19e29aae-8a93-50cf-aaf9-defa66e21e95
-- title:
--   A.e. strong measurability of pointwise directional derivatives
-- statement:
--   Let $(\alpha, \mu)$ be a measure space, $W, F$ real normed spaces, $f : \alpha \to W \to F$ and $w, v : \alpha \to W$. Assume that $f_z$ is differentiable at $w(z)$ for $\mu$-a.e. $z$, that $z \mapsto f_z(w(z))$ is a.e. strongly measurable, and that $z \mapsto f_z\big(w(z) + (n+1)^{-1} v(z)\big)$ is a.e. strongly measurable for all sufficiently large $n \in \mathbb N$. Then $z \mapsto Df_z(w(z))\,v(z)$ is a.e. strongly measurable.
--
--   **Role.** Measurability of derivative terms of superposition operators when the nonlinearity is only known to be continuous (not differentiable) in the base variable.
--
--   **Formalization Note.** "Sufficiently large" is `∀ᶠ n : ℕ in atTop`; $Df_z$ is `fderiv ℝ (f z)`.
-- source:
--   Standard measure theory (limits of measurable difference quotients)

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Measurability of pointwise directional derivatives.** Let `f : α → W → F` with `W, F` real
normed spaces, and `w, v : α → W`. Suppose `f z` is differentiable at `w z` for a.e. `z`, the map
`z ↦ f z (w z)` is a.e. strongly measurable, and so is `z ↦ f z (w z + (n + 1)⁻¹ • v z)` for all
large `n`. Then `z ↦ Df_z(w z)(v z)` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_fderiv_apply {α W F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → W → F) (w v : α → W) (hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ (f z) (w z))
    (hq : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (fun z => f z (w z + ((n : ℝ) + 1)⁻¹ • v z)) μ)
    (h0 : AEStronglyMeasurable (fun z => f z (w z)) μ) :
    AEStronglyMeasurable (fun z => fderiv ℝ (f z) (w z) (v z)) μ := by
  sorry

end Nemytskii
