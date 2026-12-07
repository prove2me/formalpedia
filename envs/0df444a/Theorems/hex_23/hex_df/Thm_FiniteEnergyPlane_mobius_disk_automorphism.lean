-- Prove2me | Theorems.hex_23.hex_df.Thm_FiniteEnergyPlane_mobius_disk_automorphism
-- name    : FiniteEnergyPlane.mobius_disk_automorphism
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:55:22.011815+00:00
-- url     : https://prove2.me/theorems/23df1837-94bd-5a52-843e-b77a549047e4
-- title:
--   Automorphisms of the unit disk: derivative, bijectivity and boundary reparametrization
-- statement:
--   Let $a\in\mathbb{C}$ with $|a|<1$, $\alpha\in\mathbb{R}$, and
--   $$\varphi(z)=e^{i\alpha}\,\frac{z-a}{1-\bar a z}.$$
--   Write $D$ and $\bar D$ for the open and the closed unit disk. Then:
--   1. for every $z\in\bar D$, $1-\bar a z\neq 0$ and $\varphi$ is complex differentiable at $z$ with
--   $$\varphi'(z)=\frac{e^{i\alpha}(1-\bar a a)}{(1-\bar a z)^2};$$
--   2. $\varphi$ is injective on $\bar D$;
--   3. $\varphi(\bar D)=\bar D$ and $\varphi(D)=D$;
--   4. there is a continuous $\psi:\mathbb{R}\to\mathbb{R}$ with $\psi(t+1)=\psi(t)+1$ for all $t$ and
--   $$\varphi(e^{2\pi i t})=e^{2\pi i\psi(t)}\qquad(t\in\mathbb{R}).$$
--
--   Role: the elementary facts about the automorphisms of the unit disk needed to reparametrize maps of the closed disk, for instance holomorphic disks with boundary on a surface.
--
--   **Formalization Note** $\varphi$ is a variable `φ : ℂ → ℂ` with the defining equation as hypothesis; $\bar a$ is `(starRingEnd ℂ) a`. The circle is `ccwLoop 1 t = 1 * exp(2πit)` of `FiniteEnergyPlane_Setting`. Item 1 is stated with `HasDerivAt`.
-- source:
--   Elementary complex analysis

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Basic properties of the disk automorphism `φ(z) = e^{iα} (z - a) / (1 - ā z)` with `|a| < 1`
and `α` real. On the closed unit disk the denominator does not vanish and `φ` has complex derivative
`e^{iα} (1 - ā a) / (1 - ā z)²`. The map `φ` is injective on the closed unit disk and maps the open
and the closed unit disk onto themselves. On the unit circle it is a degree-one reparametrization:
some continuous `ψ : ℝ → ℝ` with `ψ (t + 1) = ψ t + 1` has `φ(e^{2πit}) = e^{2πiψ(t)}`. -/
theorem mobius_disk_automorphism (a : ℂ) (ha : ‖a‖ < 1) (α : ℝ) (φ : ℂ → ℂ)
    (hφ : ∀ z, φ z = Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) :
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 - (starRingEnd ℂ) a * z ≠ 0 ∧
      HasDerivAt φ (Complex.exp (α * Complex.I) * (1 - (starRingEnd ℂ) a * a) /
        (1 - (starRingEnd ℂ) a * z) ^ 2) z) ∧
    Set.InjOn φ (closedBall 0 1) ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧
    φ '' ball 0 1 = ball 0 1 ∧
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ t, φ (ccwLoop 1 t) = ccwLoop 1 (ψ t) := by
  sorry

end FiniteEnergyPlane
