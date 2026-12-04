-- Prove2me | Theorems.hex_45.hex_42.Thm_FiniteEnergyPlane_exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv
-- name    : FiniteEnergyPlane.exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T18:38:33.844645+00:00
-- url     : https://prove2.me/theorems/4542f683-6d55-5ccd-8bcc-6f83a7f55668
-- title:
--   Smooth inverse on a neighbourhood of a compact set
-- statement:
--   Let $E,F$ be finite-dimensional real normed spaces, $U\subseteq F$ open, $f:F\to E$ a map that is $C^\infty$ on $U$, and $K\subseteq U$ compact such that $f$ is injective on $K$ and $Df(p)$ is bijective for every $p\in K$. Then there are an open set $O$ with $K\subseteq O\subseteq U$, an open set $W\subseteq E$ and a map $g:E\to F$ that is $C^\infty$ on $W$, such that
--   $$f(O)\subseteq W,\quad g(W)\subseteq O,\quad g(f(p))=p\ (p\in O),\quad f(g(y))=y\ (y\in W),$$
--   and $Df(p)$ is bijective for every $p\in O$.
--
--   Role: a smooth diffeomorphism from a neighbourhood of a compact set, for building charts along compact pieces of embedded submanifolds (tubular-type coordinates).
--
--   **Formalization Note** Smoothness is `ContDiffOn ℝ ∞` on `U` and on `W`; bijectivity is `Function.Bijective (fderiv ℝ f p)`; injectivity on `K` is `Set.InjOn f K`.
-- source:
--   Standard; auxiliary lemma for Hofer (1993), Section 3.3

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- Smooth inverse on a neighbourhood of a compact set. Let `E`, `F` be finite-dimensional real normed
spaces, `U ⊆ F` open, `f : F → E` smooth on `U`, and `K ⊆ U` compact with `f` injective on `K` and
`Df(p)` bijective for every `p ∈ K`. Then there are an open `O` with `K ⊆ O ⊆ U`, an open `W ⊆ E` and a
map `g : E → F`, smooth on `W`, such that `f` maps `O` into `W`, `g` maps `W` into `O`, `g ∘ f = id` on
`O`, `f ∘ g = id` on `W`, and `Df(p)` is bijective for every `p ∈ O`. -/
theorem exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : F → E) (U : Set F) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) :
    ∃ O : Set F, ∃ W : Set E, ∃ g : E → F, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ IsOpen W ∧
      Set.MapsTo f O W ∧ Set.MapsTo g W O ∧ (∀ p ∈ O, g (f p) = p) ∧ (∀ y ∈ W, f (g y) = y) ∧
      ContDiffOn ℝ ∞ g W ∧ ∀ p ∈ O, Function.Bijective (fderiv ℝ f p) := by
  sorry

end FiniteEnergyPlane
