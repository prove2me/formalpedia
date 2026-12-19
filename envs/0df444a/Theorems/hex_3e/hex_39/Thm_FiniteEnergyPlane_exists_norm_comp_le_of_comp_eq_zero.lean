-- Prove2me | Theorems.hex_3e.hex_39.Thm_FiniteEnergyPlane_exists_norm_comp_le_of_comp_eq_zero
-- name    : FiniteEnergyPlane.exists_norm_comp_le_of_comp_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:34:42.937866+00:00
-- url     : https://prove2.me/theorems/3e3934e0-7410-56dd-9440-c7de3dcfb63f
-- title:
--   A C^1-small perturbation of a map along which a C^2 function vanishes
-- statement:
--   Let $X$, $G$ be real normed spaces and $E$ a finite-dimensional real normed space. Let $\Psi:E\to G$ be $C^2$ on an open set $O\subset E$, and $K\subset O$ compact. Let $U\subset X$ be open and $f,f_0:X\to E$ differentiable on $U$, with $f_0(U)\subset K$, $\Psi(f_0(p))=0$ for $p\in U$, and $\|Df_0(p)\|\le M$ on $U$. Let $\varepsilon:X\to\mathbb R$ satisfy
--   $$\|f(p)-f_0(p)\|\le\varepsilon(p),\qquad \|Df(p)-Df_0(p)\|\le\varepsilon(p)\qquad(p\in U).$$
--   Then there are $\eta>0$ and $C$ such that for all $p\in U$ with $\varepsilon(p)<\eta$:
--   $$\|\Psi(f(p))\|\le C\,\varepsilon(p),\qquad \|D(\Psi\circ f)(p)\|\le C\,\varepsilon(p).$$
--
--   Role: a map that is $C^1$-close to a map along which $\Psi$ vanishes has $\Psi\circ f$ small in $C^1$, linearly in the distance; used to transfer exponential decay of a map to exponential decay of a nonlinear expression in it.
--
--   **Formalization Note** Derivatives are `fderiv ℝ`; $\varepsilon$ is an arbitrary real function (its nonnegativity on $U$ follows from the first hypothesis).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (auxiliary statement)

import Mathlib

namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff

/-- Let `Ψ` be `C²` on an open set `O` of a finite-dimensional space, `K ⊆ O` compact, and let
`f₀, f` be differentiable on an open set `U` with `f₀(U) ⊆ K`, `Ψ ∘ f₀ = 0` on `U` and `‖Df₀‖ ≤ M`.
If `‖f - f₀‖ ≤ ε` and `‖Df - Df₀‖ ≤ ε` on `U`, then for some `η > 0` and `C`, at every `p ∈ U` with
`ε(p) < η`: `‖Ψ(f p)‖ ≤ C ε(p)` and `‖D(Ψ ∘ f)(p)‖ ≤ C ε(p)`. -/
theorem exists_norm_comp_le_of_comp_eq_zero {X E G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ψ : E → G) (O : Set E) (hO : IsOpen O) (hΨ : ContDiffOn ℝ 2 Ψ O)
    (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (U : Set X) (hU : IsOpen U) (f f₀ : X → E)
    (hf : DifferentiableOn ℝ f U) (hf₀ : DifferentiableOn ℝ f₀ U)
    (hf₀K : ∀ p ∈ U, f₀ p ∈ K) (hzero : ∀ p ∈ U, Ψ (f₀ p) = 0)
    (M : ℝ) (hM : ∀ p ∈ U, ‖fderiv ℝ f₀ p‖ ≤ M)
    (ε : X → ℝ) (h0 : ∀ p ∈ U, ‖f p - f₀ p‖ ≤ ε p)
    (h1 : ∀ p ∈ U, ‖fderiv ℝ f p - fderiv ℝ f₀ p‖ ≤ ε p) :
    ∃ η > 0, ∃ C : ℝ, ∀ p ∈ U, ε p < η →
      ‖Ψ (f p)‖ ≤ C * ε p ∧ ‖fderiv ℝ (fun q => Ψ (f q)) p‖ ≤ C * ε p := by
  sorry

end FiniteEnergyPlane
