-- Prove2me | Theorems.hex_01.hex_46.Thm_FiniteEnergyPlane_exists_linearFunctionals_eq_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_linearFunctionals_eq_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:08:39.683094+00:00
-- url     : https://prove2.me/theorems/0146f063-9b87-5e20-9e5e-d190435d173b
-- title:
--   Embedded holomorphic disks near a given one are determined by four bounded linear functionals
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic, and let $r<\rho$. Let $u$ be an embedded $\tilde J$-holomorphic disk with boundary loop in $e(B_r)$ of winding number $1$ around $e(z_0)$.
--
--   Write $\mathcal M$ for the set of embedded $\tilde J$-holomorphic disks with boundary loop in $e(B_r)$ of winding number $1$ around $e(z_0)$, and for maps $w,w'$ that are $C^1$ on the closed unit disk $\bar D$ let
--   $$d_1(w,w')=\sup_{z\in\bar D}\max\big(|w(z)-w'(z)|,\ \|Dw(z)-Dw'(z)\|\big),$$
--   with derivatives taken within $\bar D$. Then there are $\delta>0$, $C$ and real linear functionals $\ell_0,\dots,\ell_3$ on maps $\mathbb{C}\to\mathbb{R}^4$ with $|\ell_i(f)|\le C\sup_{\bar D}|f|$ such that:
--
--   1. the $3\times3$ matrix $\big(\ell_i(Du\cdot X_j)\big)_{i,j<3}$ is invertible, where $X_0(z)=1-z^2$, $X_1(z)=i(1+z^2)$, $X_2(z)=iz$;
--   2. if $w,w'\in\mathcal M$, $d_1(w,u)\le\delta$, $d_1(w',u)\le\delta$ and $\ell_i(w)=\ell_i(w')$ for $i=0,\dots,3$, then $w=w'$ on $\bar D$.
--
--   So, as parametrized maps, the disks of $\mathcal M$ near $u$ are determined by four real numbers, three of which are transverse to the reparametrizations of $u$ by automorphisms of the disk.
--
--   Role: the local structure of $\mathcal M$ near $u$ used in `FiniteEnergyPlane.exists_imageCoordinate_of_isEmbeddedHoloDisk` (Hofer 1993, Theorem 18).
--
--   **Formalization Note** The functionals are `ℓ : Fin 4 → (ℂ → V 1) →ₗ[ℝ] ℝ`; item 1 is `det ≠ 0` of `Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (fun z => fderivWithin ℝ u (closedBall 0 1) z (X j z))`. $d_1(w,u)\le\delta$ is written pointwise with `fderivWithin ℝ · (closedBall 0 1)`. Membership in $\mathcal M$ is `IsEmbeddedHoloDisk H J e z₀ (ball 0 r)`; the hypotheses are those of `FiniteEnergyPlane.exists_imageCoordinate_of_isEmbeddedHoloDisk`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one characteristic
zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk with boundary
loop in `e({|z| < r})`, `r < ρ`, winding once around `e z₀`. Then there are `δ > 0` and four linear
functionals `ℓ₀, …, ℓ₃` on maps `ℂ → V 1`, bounded by the supremum norm on the closed unit disk `D̄`, such
that the `3 × 3` matrix `ℓᵢ (Du · Xⱼ)` (`i, j < 3`) is invertible, where `X₀ = 1 - z²`, `X₁ = i (1 + z²)`,
`X₂ = i z` and `Du` is the derivative within `D̄`, and such that two such disks `w`, `w'` that are
`δ`-close to `u` in `C¹(D̄)` and have `ℓᵢ w = ℓᵢ w'` for all four `i` agree on `D̄`. -/
theorem exists_linearFunctionals_eq_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) :
    ∃ (δ C : ℝ) (ℓ : Fin 4 → (ℂ → V 1) →ₗ[ℝ] ℝ), 0 < δ ∧
      (∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b) ∧
      (Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (fun z => fderivWithin ℝ u (closedBall 0 1) z
        (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2), fun z => Complex.I * z] j z))).det ≠
        0 ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z := by
  sorry

end FiniteEnergyPlane
