-- Prove2me | Theorems.hex_41.hex_3d.Thm_FiniteEnergyPlane_exists_pos_eq_of_image_slice_eq
-- name    : FiniteEnergyPlane.exists_pos_eq_of_image_slice_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:38:16.53471+00:00
-- url     : https://prove2.me/theorems/413d646a-7640-5d37-9113-3c167937c203
-- title:
--   Slices of a C¹ immersion of (-ε, ε) × D̄ near an injective slice have distinct images
-- statement:
--   Let $E$ be a real normed space, $\varepsilon>0$, $\bar D\subset\mathbb{C}$ the closed unit disk, and $\Phi:\mathbb{R}\times\mathbb{C}\to E$ a map that is $C^1$ on $(-\varepsilon,\varepsilon)\times\bar D$ with injective derivative (within this set) at every point of it. Assume $z\mapsto\Phi(0,z)$ is injective on $\bar D$. Then there is $\delta\in(0,\varepsilon]$ such that for $\tau,\tau'\in(-\delta,\delta)$,
--   $$\Phi(\tau,\bar D)=\Phi(\tau',\bar D)\ \Longrightarrow\ \tau=\tau'.$$
--
--   Role: one of the inputs of `FiniteEnergyPlane.eventually_image_eq_of_holoDisk_family`; for a one-parameter family of embedded disks through an embedded disk, it says that different members near the given one have different images.
--
--   **Formalization Note** $C^1$ is `ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1)` and the derivative is `fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1)`. $\Phi$ itself is not assumed injective.
-- source:
--   Elementary real analysis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric

/-- Let `Φ : ℝ × ℂ → E` be `C¹` on `(-ε, ε) × D̄` with injective derivative (within this set) at every point,
and injective on the slice `{0} × D̄`. Then for some `δ ∈ (0, ε]` the slices `Φ(τ, D̄)`, `|τ| < δ`, are pairwise
distinct. -/
theorem exists_pos_eq_of_image_slice_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × ℂ → E)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (hΦd : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
      Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p))
    (hinj : Set.InjOn (fun z => Φ (0, z)) (closedBall 0 1)) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ τ ∈ Set.Ioo (-δ) δ, ∀ τ' ∈ Set.Ioo (-δ) δ,
      (fun z => Φ (τ, z)) '' closedBall 0 1 = (fun z => Φ (τ', z)) '' closedBall 0 1 → τ = τ' := by
  sorry

end FiniteEnergyPlane
