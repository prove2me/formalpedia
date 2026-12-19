-- Prove2me | Theorems.hex_3e.hex_b4.Thm_FiniteEnergyPlane_exists_jtilde_complex_frame_reeb
-- name    : FiniteEnergyPlane.exists_jtilde_complex_frame_reeb
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T07:09:03.320811+00:00
-- url     : https://prove2.me/theorems/3eb45bce-780c-56a0-8474-bcdbff3fafed
-- title:
--   A global complex frame adapted to the radial and Reeb directions
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped with Reeb field $R$, $J$ a compatible complex structure on $\xi$, and $\tilde J$ the associated almost complex structure on $\mathbb R^4\setminus\{0\}$. There are smooth families of real-linear maps $\Phi_y:\mathbb C^2\to\mathbb R^4$, $\Psi_y:\mathbb R^4\to\mathbb C^2$, $y\ne0$, with $\Psi_y=\Phi_y^{-1}$, $\Phi_y\circ i=\tilde J(y)\circ\Phi_y$, and for every $x\in S$
--   $$\Psi_x(x)=(\tfrac12,0),\qquad \Psi_x(R(x))=(i,0).$$
--
--   Role: a global trivialization of $(T(\mathbb R^4\setminus\{0\}),\tilde J)$ whose first factor is the complex line spanned by the radial and Reeb directions along $S$. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: smoothness is `ContDiffOn ℝ ∞` on `{y | y ≠ 0}`; $\tilde J$ is `Jtilde H J`, and the symplectization direction $\partial_a$ at $x\in S$ is $2x$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- For a strictly star-shaped `S = H⁻¹(1) ⊂ ℝ⁴` and a compatible complex structure `J` on `ξ` there are
smooth families, for `y ≠ 0`, of mutually inverse real-linear maps `Φ y : ℂ² → ℝ⁴` and
`Ψ y : ℝ⁴ → ℂ²` such that `Φ y` intertwines `i` with `J̃(y)`, and for `x ∈ S`
`Ψ x x = (1/2, 0)` and `Ψ x (R(x)) = (i, 0)`, where `R` is the Reeb field. -/
theorem exists_jtilde_complex_frame_reeb (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (Ψ : V 1 → V 1 →L[ℝ] (ℂ × ℂ)),
      ContDiffOn ℝ ∞ Φ {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ Ψ {y | y ≠ 0} ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Ψ y (Φ y w) = w) ∧
      (∀ y : V 1, y ≠ 0 → ∀ v : V 1, Φ y (Ψ y v) = v) ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Φ y (Complex.I • w) = Jtilde H J y (Φ y w)) ∧
      ∀ x ∈ energySurface H, Ψ x x = (1 / 2, 0) ∧ Ψ x (reeb H x) = (Complex.I, 0) := by
  sorry

end FiniteEnergyPlane
