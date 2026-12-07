-- Prove2me | Theorems.hex_11.hex_aa.Thm_FiniteEnergyPlane_eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel
-- name    : FiniteEnergyPlane.eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:52:24.74578+00:00
-- url     : https://prove2.me/theorems/11aaaf33-5937-4cc9-8770-d7db1f9e88e3
-- title:
--   Embedded holomorphic disks near a given one are determined by functionals separating the linearized kernel
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic, and let $r<\rho$. Let $u$ be an embedded $\tilde J$-holomorphic disk whose boundary loop is $t\mapsto e(c_0(t))$ with $c_0$ in $B_r$ and $c_0-z_0$ of winding number $1$.
--
--   Write
--   $$L\xi=\frac{d}{d\tau}\Big|_{\tau=0}\big(\partial_s+\tilde J\,\partial_t\big)(u+\tau\xi)$$
--   for the linearization at $u$, and call $\kappa:\mathbb{C}\to\mathbb{R}^4$ a *kernel field* if $\kappa$ is smooth on the closed unit disk $\bar D$, $\kappa(e^{2\pi it})$ is tangent to $e$ at $c_0(t)$ for every $t$, and $L\kappa=0$ on the open unit disk.
--
--   Let $\ell_1,\dots,\ell_n$ be real linear functionals on maps $\mathbb{C}\to\mathbb{R}^4$ with $|\ell_i(f)|\le C\sup_{\bar D}|f|$ that separate the kernel fields: a kernel field $\kappa$ with $\ell_i(\kappa)=0$ for all $i$ vanishes on $\bar D$. For maps $w,w'$ that are $C^1$ on $\bar D$ let
--   $$d_1(w,w')=\sup_{z\in\bar D}\max\big(|w(z)-w'(z)|,\ \|Dw(z)-Dw'(z)\|\big),$$
--   with derivatives taken within $\bar D$.
--
--   Then there is $\delta>0$ such that: if $w,w'$ are embedded $\tilde J$-holomorphic disks with boundary loops in $e(B_r)$ winding once around $e(z_0)$, $d_1(w,u)\le\delta$, $d_1(w',u)\le\delta$ and $\ell_i(w)=\ell_i(w')$ for all $i$, then $w=w'$ on $\bar D$.
--
--   Role: local injectivity of finitely many linear coordinates on the space of embedded holomorphic disks near $u$; the analytic core of `FiniteEnergyPlane.exists_linearFunctionals_eq_of_isEmbeddedHoloDisk` (Hofer 1993, Theorem 18).
--
--   **Formalization Note** Kernel fields are written exactly as in `FiniteEnergyPlane.exists_subseq_tendsto_linearization_kernel`: `ContDiffOn ℝ ∞ κ (closedBall 0 1)`, `κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))` and `deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0` on `ball 0 1`. The boundary loop is given as `hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀`. The functionals are `ℓ : Fin n → (ℂ → V 1) →ₗ[ℝ] ℝ` with the bound `∀ i f b, (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b`. $d_1(w,u)\le\delta$ is written pointwise with `fderivWithin ℝ · (closedBall 0 1)`. Membership is `IsEmbeddedHoloDisk H J e z₀ (ball 0 r)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one characteristic
zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk whose
boundary loop is `t ↦ e (c₀ t)` with `c₀` in `{|z| < r}`, `r < ρ`, winding once around `z₀`. Write
`L ξ = d/dτ|₀ (∂ₛ + J̃ ∂ₜ)(u + τ ξ)`. Let `ℓ₁, …, ℓₙ` be real linear functionals on maps `ℂ → V 1`,
bounded by `C` times the supremum norm on the closed unit disk `D̄`, that separate the kernel of `L`:
every `κ` smooth on `D̄`, tangent to `e` at `c₀ t` at the boundary point `e^{2πit}`, with `L κ = 0` on the
open disk and `ℓᵢ κ = 0` for all `i`, vanishes on `D̄`. Then there is `δ > 0` such that two embedded
`J̃`-holomorphic disks `w`, `w'` with boundary loops in `e({|z| < r})` winding once around `e z₀`, both
`δ`-close to `u` in `C¹(D̄)` and with `ℓᵢ w = ℓᵢ w'` for all `i`, agree on `D̄`. -/
theorem eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀) {n : ℕ} (C : ℝ)
    (ℓ : Fin n → (ℂ → V 1) →ₗ[ℝ] ℝ)
    (hℓ : ∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hsep : ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      (∀ i, ℓ i κ = 0) → ∀ z ∈ closedBall (0 : ℂ) 1, κ z = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z := by
  sorry

end FiniteEnergyPlane
