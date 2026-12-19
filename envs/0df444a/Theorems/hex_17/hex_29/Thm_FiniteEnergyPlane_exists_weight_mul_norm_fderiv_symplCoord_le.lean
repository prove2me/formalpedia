-- Prove2me | Theorems.hex_17.hex_29.Thm_FiniteEnergyPlane_exists_weight_mul_norm_fderiv_symplCoord_le
-- name    : FiniteEnergyPlane.exists_weight_mul_norm_fderiv_symplCoord_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T16:09:53.782473+00:00
-- url     : https://prove2.me/theorems/1729c057-ade7-5c2b-ba9c-db4476ac9a76
-- title:
--   Weighted derivative bound for the symplectization coordinates of a punctured disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped with a compatible complex structure $J$ on $\xi$, and let $(\Gamma_0,u_0)$ be a finite-energy punctured $\tilde J$-holomorphic disk with boundary on a disk $e$ in $S$, whose ends at the points of $\Gamma_0$ are negative and nondegenerate. Let $w(z)=\prod_{q\in\Gamma_0}|z-q|$ and write $[y]=(a(y),x(y))\in\mathbb R\times S$ for the symplectization coordinates of $y=e^{2a}x$.
--
--   There is $B$ such that $w(z)\,\|D[u_0](z)\|\le B$ for all $z$ in the open unit disk minus $\Gamma_0$.
--
--   Role: the derivative of $u_0$ is bounded in the cylindrical metric, up to the punctures and the boundary. Used for `FiniteEnergyPlane.exists_diffeo_close_of_isExpC1Close_puncturedDisk`.
--
--   **Formalization Note** $[y]$ is `symplCoord H y`, $w$ is `cylWeight Γ₀`, the curve is an `IsDiskCurve`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Weighted derivative bound for the symplectization coordinates of a punctured disk. Let `(Γ₀, u₀)` be a finite-energy punctured
`J̃`-holomorphic disk with boundary on `e` whose ends are negative and nondegenerate, and `w = cylWeight Γ₀`. Then `w ‖D(symplCoord H ∘ u₀)‖`
is bounded on the open unit disk minus `Γ₀`. -/
theorem exists_weight_mul_norm_fderiv_symplCoord_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (z₀ : ℂ) (A : Set ℂ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H J e z₀ A Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z * ‖fderiv ℝ (fun y => symplCoord H (u₀ y)) z‖ ≤ B := by
  sorry

end FiniteEnergyPlane
