-- Prove2me | Theorems.hex_41.hex_16.Thm_FredholmBanach_exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm
-- name    : FredholmBanach.exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T21:32:58.595872+00:00
-- url     : https://prove2.me/theorems/4116ab10-4016-5267-84fa-b6650752883b
-- title:
--   Splitting a surjection whose second partial map is Fredholm
-- statement:
--   Let $\Lambda$, $E$, $Z$ be real normed spaces and let $L : \Lambda \times E \to Z$ be a surjective continuous linear map whose restriction $A = L(0,\cdot) : E \to Z$ is a Fredholm operator. Then there exist
--
--   - a finite-dimensional subspace $\Lambda_0 \subseteq \Lambda$ with $\dim \Lambda_0 = \dim (Z / \operatorname{im} A)$,
--   - a topological complement $\Lambda_1$ of $\Lambda_0$ in $\Lambda$, and
--   - a topological complement $E_1$ of $\ker A$ in $E$,
--
--   such that the map $\Lambda_0 \times E_1 \to Z$, $(b, x) \mapsto L(b, x)$, is bijective.
--
--   This is the linear normal form behind the parametric (Sard–Smale) transversality theorem: it splits the parameter space and the fibre space so that the linearisation becomes an isomorphism on a product of complements.
--
--   **Formalization Note.** Fredholm is Mathlib's `ContinuousLinearMap.IsFredholm` (strict, closed range of finite codimension, finite-dimensional complemented kernel). "Topological complement" is `Submodule.IsTopCompl` (algebraic complement with continuous projection). The cokernel dimension is `Module.finrank ℝ (Z ⧸ range A)`.
-- source:
--   Standard Fredholm linear algebra; used in S. Smale, An infinite dimensional version of Sard's theorem, Amer. J. Math. 87 (1965), and in H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III, Thm 1.15

import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FredholmBanach

/-- Let `L : Λ × E → Z` be a surjective continuous linear map between real normed spaces whose
restriction `A = L ∘ inr : E → Z` to the second factor is Fredholm. Then there are a
finite-dimensional subspace `Λ₀ ⊆ Λ` with `dim Λ₀ = dim (Z ⧸ range A)`, a topological complement
`Λ₁` of `Λ₀` in `Λ`, and a topological complement `E₁` of `ker A` in `E`, such that
`(b, x) ↦ L (b, x)` is a bijection `Λ₀ × E₁ → Z`. -/
theorem exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Λ × E →L[ℝ] Z) (hL : L.range = ⊤)
    (hA : (L.comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm) :
    ∃ (Λ₁ Λ₀ : Submodule ℝ Λ) (E₁ : Submodule ℝ E),
      Submodule.IsTopCompl Λ₁ Λ₀ ∧ Submodule.IsTopCompl (L.comp (ContinuousLinearMap.inr ℝ Λ E)).ker E₁ ∧
      FiniteDimensional ℝ Λ₀ ∧
      Module.finrank ℝ Λ₀ =
        Module.finrank ℝ (Z ⧸ (L.comp (ContinuousLinearMap.inr ℝ Λ E)).range) ∧
      Function.Bijective (fun v : Λ₀ × E₁ => L ((v.1 : Λ), (v.2 : E))) := by
  sorry

end FredholmBanach
