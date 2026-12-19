-- Prove2me | Theorems.hex_36.hex_be.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_pullback_of_bijective_fderiv
-- name    : FiniteEnergyPlane.tendstoCInftyLocOn_pullback_of_bijective_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:28:03.063542+00:00
-- url     : https://prove2.me/theorems/36bef4b6-2e1c-535c-a8a2-4ac939796aca
-- title:
--   Pullback of endomorphism fields by a local diffeomorphism is continuous in C-infinity-loc
-- statement:
--   Let $E,F$ be finite-dimensional real vector spaces, $W\subseteq E$ and $O\subseteq F$ open, and $f:O\to W$ a $C^\infty$ map whose derivative $Df(p)$ is bijective at every $p\in O$. Let $J_\nu,J:W\to\mathrm{End}(E)$ be $C^\infty$ with $J_\nu\to J$ in $C^\infty_{loc}(W)$. Then
--   $$f^*J_\nu(p)=Df(p)^{-1}\,J_\nu(f(p))\,Df(p)\ \longrightarrow\ f^*J(p)=Df(p)^{-1}\,J(f(p))\,Df(p)$$
--   in $C^\infty_{loc}(O)$: every derivative converges uniformly on compact subsets of $O$.
--
--   **Role.** Complements `isAlmostComplexOn_pullback_of_bijective_fderiv`: it lets convergent sequences of almost complex structures be transported to a chart, for instance one that flattens a totally real boundary surface.
--
--   **Formalization note.** $Df(p)^{-1}$ is `ContinuousLinearMap.inverse`. No relation $J^2=-1$ is assumed.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorems 22-24; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Pulling back by a local diffeomorphism is continuous in `C^∞_loc`. Let `J_ν → J` in `C^∞_loc` be smooth
families of endomorphisms on an open set `W` of a finite-dimensional space `E`, and let `f : F → E` be `C^∞` on
an open set `O ⊆ F`, with `f(O) ⊆ W` and bijective derivative at every point of `O`. Then
`(Df p)⁻¹ ∘ J_ν(f p) ∘ Df p → (Df p)⁻¹ ∘ J(f p) ∘ Df p` in `C^∞_loc` on `O`. -/
theorem tendstoCInftyLocOn_pullback_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (W : Set E)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hJν : ∀ ν, ContDiffOn ℝ ∞ (Jν ν) W)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J W) (f : F → E) (O : Set F) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfW : Set.MapsTo f O W)
    (hbij : ∀ p ∈ O, Function.Bijective (fderiv ℝ f p)) :
    JHolomorphic.TendstoCInftyLocOn
      (fun ν p => (fderiv ℝ f p).inverse.comp ((Jν ν (f p)).comp (fderiv ℝ f p)))
      (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) O := by
  sorry

end FiniteEnergyPlane
