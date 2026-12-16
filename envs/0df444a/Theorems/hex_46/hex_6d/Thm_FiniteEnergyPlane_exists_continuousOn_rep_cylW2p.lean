-- Prove2me | Theorems.hex_46.hex_6d.Thm_FiniteEnergyPlane_exists_continuousOn_rep_cylW2p
-- name    : FiniteEnergyPlane.exists_continuousOn_rep_cylW2p
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T23:23:51.413912+00:00
-- url     : https://prove2.me/theorems/466d5e1e-1acb-544d-8e0c-df4eb698d202
-- title:
--   Bounded continuous representatives of the cylindrical $W^{2,4}$ space over a punctured disk
-- statement:
--   Let $\Gamma_0$ be a finite subset of the open unit disk, $D^*=\{|z|<1\}\setminus\Gamma_0$ and $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$. We use the objects of the definition `FiniteEnergyPlane_GraphChart`: the measure $w^{-2}\,dA$ on the open unit disk and the space $W^{2,4}_{\Gamma_0}$ of the cylindrical metric with real boundary values, a closed space of weighted $L^4$ 2-jets $x=(v,w\,Dv,w^2D^2v)$.
--
--   Then there are a linear map $U$ from $W^{2,4}_{\Gamma_0}$ to functions $\mathbb{C}\to\mathbb{C}\times\mathcal L^1$ ($\mathcal L^1$ the real linear maps $\mathbb{C}\to\mathbb{C}$) and a constant $C$ such that for every $x=(v,w\,Dv,w^2D^2v)$:
--   - $Ux$ is continuous on $D^*$;
--   - $|Ux(z)|\le C\|x\|$ for all $z\in D^*$;
--   - $Ux=(v,w\,Dv)$ almost everywhere for $w^{-2}\,dA$.
--
--   Role: the Sobolev embedding of the cylindrical $W^{2,4}$ space into bounded continuous functions; it makes pointwise nonlinear operations on these jets well defined, e.g. for `FiniteEnergyPlane.graphDbarMap_contDiffOn_puncturedDisk` (Hofer–Wysocki–Zehnder (1999), Theorem 1.15).
--
--   **Formalization Note** The space is `cylW2p Γ₀ : Submodule ℝ (CylJet2 Γ₀)`, the measure `cylDiskMeasure Γ₀`, the hypothesis `(Γ₀ : Set ℂ) ⊆ ball 0 1`. The map is `U : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ))`; the a.e. identity is `U x z = ((x : CylJet2 Γ₀).1 z, (x : CylJet2 Γ₀).2.1 z)`; $D^*$ is `ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (spaces $H^{2,p}_\delta$ on the punctured disk); Sobolev embedding on manifolds of bounded geometry

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Bounded continuous representatives in the cylindrical `W^{2,4}` space.** For a finite set
`Γ₀` of punctures in the open unit disk, there are a linear map `U` from `cylW2p Γ₀` to functions
`ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ)` and a constant `C` such that, for every `x = (v, w Dv, w² D²v)`, the
function `U x` is continuous on the punctured open disk, bounded there by `C ‖x‖`, and agrees
`cylDiskMeasure Γ₀`-almost everywhere with `(v, w Dv)`. -/
theorem exists_continuousOn_rep_cylW2p (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ (U : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ))) (C : ℝ),
      (∀ x, ContinuousOn (U x) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      (∀ x, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖U x z‖ ≤ C * ‖x‖) ∧
      ∀ x, ∀ᵐ z ∂cylDiskMeasure Γ₀,
        U x z = ((x : CylJet2 Γ₀).1 z, (x : CylJet2 Γ₀).2.1 z) := by
  sorry

end FiniteEnergyPlane
