-- Prove2me | Theorems.hex_35.hex_7a.Thm_FiniteEnergyPlane_exists_contDiff_hilbert_feature_dense
-- name    : FiniteEnergyPlane.exists_contDiff_hilbert_feature_dense
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T11:11:41.281624+00:00
-- url     : https://prove2.me/theorems/357a0bf4-f0eb-5bde-827f-d8dc03c373e3
-- title:
--   A separable Hilbert space with a smooth feature map whose functionals are uniformly dense on compact sets
-- statement:
--   Let $\iota$ be a finite index set. There exist a separable real Hilbert space $\Lambda$ and a $C^\infty$ map $F:\mathbb{R}^\iota\to\Lambda$ with the following property: for every compact set $K\subset\mathbb{R}^\iota$, every function $f:\mathbb{R}^\iota\to\mathbb{R}$ continuous on $K$, and every $\varepsilon>0$, there is $q\in\Lambda$ with
--   $$\big|\langle q, F(y)\rangle - f(y)\big|\le\varepsilon\qquad\text{for all }y\in K.$$
--
--   In other words, the smooth functions $y\mapsto\langle q,F(y)\rangle$ form a linear family parametrized by a separable Hilbert space, depend smoothly on $(q,y)$ jointly, and are uniformly dense in $C(K)$ for every compact $K$. Such a family serves as a separable Banach space of smooth perturbations, as needed for Sard–Smale genericity arguments.
--
--   **Formalization Note.** $\Lambda$ is an existentially chosen `Type` with `NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace` and `TopologicalSpace.SeparableSpace` instances; $\langle q,F(y)\rangle$ is `inner ℝ q (F y)`; $\mathbb{R}^\iota$ is `ι → ℝ` with its sup norm.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (parameter families of almost complex structures)

import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- There is a separable real Hilbert space `Λ` and a smooth map `F : ℝ^ι → Λ` such that the
functions `y ↦ ⟪q, F y⟫`, `q ∈ Λ`, approximate every continuous function uniformly on every compact
set. -/
theorem exists_contDiff_hilbert_feature_dense (ι : Type) [Fintype ι] :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : InnerProductSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (F : (ι → ℝ) → Λ), ContDiff ℝ ∞ F ∧
      ∀ K : Set (ι → ℝ), IsCompact K → ∀ f : (ι → ℝ) → ℝ, ContinuousOn f K → ∀ ε : ℝ, 0 < ε →
        ∃ q : Λ, ∀ y ∈ K, |inner ℝ q (F y) - f y| ≤ ε := by
  sorry

end FiniteEnergyPlane
