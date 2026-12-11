-- Prove2me | Theorems.hex_05.hex_16.Thm_FiniteEnergyPlane_exists_leafExitMap
-- name    : FiniteEnergyPlane.exists_leafExitMap
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T20:23:05.253425+00:00
-- url     : https://prove2.me/theorems/05163b78-69a0-5579-8309-5ef19de24a5b
-- title:
--   The exit map of the characteristic leaves of a spanning disk is injective along transverse loops
-- statement:
--   Let $e:\mathbb{C}\to\mathbb{R}^4$ be smooth, with characteristic field $V$ (the vector field on the parameter plane with $(ds\wedge dt)(V,\cdot)=e^*\lambda_0$). Assume $V(z_0)=0$ for a point $z_0$ of the open unit disk, every characteristic leaf of the closed unit disk $\bar D$ issues from $z_0$ and reaches the unit circle, and $e^*\lambda_0(iz)>0$ for $|z|=1$.
--
--   Then there is a map $E:\mathbb{C}\to\mathbb{C}$ with:
--   1. $E$ is continuous on $\bar D\setminus\{z_0\}$ and $|E(z)|=1$ there;
--   2. $E(z)=z$ for $|z|=1$;
--   3. $E(p)=E(q)$ whenever $p\in\bar D\setminus\{z_0\}$ and $p,q$ lie on the same characteristic leaf in $\bar D$;
--   4. for every $C^1$ curve $c:\mathbb{R}\to\bar D\setminus\{z_0\}$ with $e^*\lambda_0(c'(t))\ne0$ for all $t$, the map $E\circ c$ is locally injective; if moreover $c$ is $1$-periodic with winding number $1$ around $z_0$, then $E\circ c$ is injective on $[0,1)$.
--
--   Role: $E$ labels the characteristic leaves of the disk by their points on the unit circle, so that statements about which leaves a curve meets become statements about loops on the circle.
--
--   **Formalization Note** The characteristic field is `charField e`, leaves are `SameLeaf e`, the leaf hypothesis is `LeavesRadiateFrom e z₀`, transversality is `liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0`, and the winding hypothesis is `HasLoopWind (fun t => c t - z₀) 1` (which includes periodicity).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), § 2 (the leaf parametrization by the circle)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- The leaf exit map of a disk. Let `e : ℂ → V 1` be smooth, with characteristic field vanishing at `z₀` in
the open unit disk, every leaf of the closed unit disk issuing from `z₀` and reaching the unit circle,
and `e*λ₀(i z) > 0` on the unit circle. There is a map `E`, continuous on the closed unit disk minus
`z₀`, with values on the unit circle, equal to the identity on the unit circle and constant along
characteristic leaves, such that for every `C¹` curve `c` in the closed disk minus `z₀` that is
transverse to the characteristic field, `E ∘ c` is locally injective, and injective on `[0, 1)` when
`c` is a loop winding once around `z₀`. -/
theorem exists_leafExitMap (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z))) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → E z ∈ sphere (0 : ℂ) 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, E z = z) ∧
      (∀ p q : ℂ, p ∈ closedBall (0 : ℂ) 1 → p ≠ z₀ → SameLeaf e p q → E p = E q) ∧
      ∀ c : ℝ → ℂ, ContDiff ℝ 1 c → (∀ t, c t ∈ closedBall (0 : ℂ) 1) → (∀ t, c t ≠ z₀) →
        (∀ t, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
        (∀ t₀ : ℝ, ∃ ε > 0, InjOn (fun t => E (c t)) (ball t₀ ε)) ∧
        (HasLoopWind (fun t => c t - z₀) 1 → InjOn (fun t => E (c t)) (Ico 0 1)) := by
  sorry

end FiniteEnergyPlane
