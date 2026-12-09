-- Prove2me | Theorems.hex_2d.hex_89.Thm_FiniteEnergyPlane_surjective_of_apply_diskJet2_eq_linearization
-- name    : FiniteEnergyPlane.surjective_of_apply_diskJet2_eq_linearization
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T18:46:18.99698+00:00
-- url     : https://prove2.me/theorems/2d89b346-29a4-5a9e-9fd6-f47440be2ece
-- title:
--   An operator on $W^{2,4}_T$ acting as an onto linearization on smooth tangent sections is onto with finite-dimensional kernel
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   For a vector field $\eta:\bar D\to\mathbb{R}^4$ put $L\eta(z)=\frac{d}{d\tau}\big|_{\tau=0}\big(\partial_s+\tilde J_0(u_0+\tau\eta)\partial_t\big)(u_0+\tau\eta)(z)$ for $z\in D$, the linearization at $u_0$ of the Cauchy–Riemann operator of $\tilde J_0$. Assume that for every $f$ smooth on $\bar D$ there is $\eta$ smooth on $\bar D$ with $\eta(e^{2\pi it})\in T_t$ for all $t$ and $L\eta=f$ on $D$.
--
--   Let $W^{2,4}_T\subset L^4(D)^3$ be the closure of the $L^4$ 2-jets $(\eta,D\eta,D^2\eta)$ of the maps $\eta$ smooth on $\bar D$ with $\eta(e^{2\pi it})\in T_t$ for all $t$ ("smooth tangent sections"), and $W^{1,4}\subset L^4(D)^2$ the closure of the 1-jets $(g,Dg)$ of the maps $g$ smooth on $\bar D$ (definition `FiniteEnergyPlane_DiskSobolevJets`). Let $T:W^{2,4}_T\to W^{1,4}$ be a continuous linear operator with $T(\eta,D\eta,D^2\eta)=(L\eta,D(L\eta))$ in $L^4(D)^2$ for every smooth tangent section $\eta$. Then $T$ is onto and its kernel is finite-dimensional.
--
--   Role: the derivative at $0$ of the chart Cauchy–Riemann operator around $u_0$ is onto with finite-dimensional kernel (Hofer 1993, Theorem 17).
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J_0$ is `Jtilde H J₀`, and $u\mapsto\partial_su+\tilde J_0(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J₀)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`. $W^{2,4}_T$ is `diskW2p e c₀`, $W^{1,4}$ is `diskW1p`, the jets are `diskJet2`, `diskJet1`, smooth tangent sections are `diskTangentSections e c₀`, and $F_\Phi$ is `chartDbarOp e c₀ Φ (Jtilde H J₀)`; both spaces carry the norm of the product of $L^4$ spaces.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- D-L: a continuous linear operator `W^{2,4}_T → W^{1,4}` that acts on the 2-jet of every smooth
tangent section `η` as the linearization `L η` is onto and has a finite-dimensional kernel, when `L`
is onto the maps smooth on the closed disk. -/
theorem surjective_of_apply_diskJet2_eq_linearization (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (T : diskW2p e c₀ →L[ℝ] diskW1p)
    (hT : ∀ (η : ℂ → V 1) (_ : η ∈ diskTangentSections e c₀) (hmem : diskJet2 η ∈ diskW2p e c₀),
      (T ⟨_, hmem⟩ : DiskJet1) =
        diskJet1 fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0) :
    Function.Surjective T ∧
      FiniteDimensional ℝ (LinearMap.ker (T : diskW2p e c₀ →ₗ[ℝ] diskW1p)) := by
  sorry

end FiniteEnergyPlane
