-- Prove2me | Theorems.hex_42.hex_17.Thm_FiniteEnergyPlane_exists_contDiffOn_inverse_of_bijective_fderiv
-- name    : FiniteEnergyPlane.exists_contDiffOn_inverse_of_bijective_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T20:20:27.043713+00:00
-- url     : https://prove2.me/theorems/421779a9-7694-5a04-a628-082bfbbf55e7
-- title:
--   Smooth local inverse with explicit open domains
-- statement:
--   Let $E,F$ be finite-dimensional real normed spaces, $f:F\to E$ a $C^\infty$ map and $p_0\in F$ such that $Df(p_0)$ is bijective, and let $G$ be a neighbourhood of $p_0$. Then there are open sets $O\subseteq G$ with $p_0\in O$ and $W\subseteq E$, and a map $g:E\to F$ that is $C^\infty$ on $W$, such that
--   $$f(O)\subseteq W,\quad g(W)\subseteq O,\quad g(f(p))=p\ (p\in O),\quad f(g(y))=y\ (y\in W),$$
--   and $Df(p)$ is bijective for every $p\in O$.
--
--   Role: a smooth local inverse with explicit domains, in a form convenient for building charts.
--
--   **Formalization Note** Smoothness is `ContDiff ℝ ∞` / `ContDiffOn ℝ ∞`; bijectivity is `Function.Bijective (fderiv ℝ f p)`; $G$ is given by `G ∈ 𝓝 p₀`.
-- source:
--   Standard; auxiliary lemma for Hofer (1993), Section 3.3

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- Smooth local inverse at a point with bijective derivative. Let `f : F → E` be a `C^∞` map between
finite-dimensional real normed spaces whose derivative at `p₀` is bijective, and let `G` be a neighbourhood
of `p₀`. Then there are an open `O ⊆ G` containing `p₀`, an open `W` and a map `g : E → F`, `C^∞` on `W`,
such that `f` maps `O` into `W`, `g` maps `W` into `O`, `g ∘ f = id` on `O`, `f ∘ g = id` on `W`, and the
derivative of `f` is bijective at every point of `O`. -/
theorem exists_contDiffOn_inverse_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → E) (hf : ContDiff ℝ ∞ f) (p₀ : F)
    (hp₀ : Function.Bijective (fderiv ℝ f p₀)) (G : Set F) (hG : G ∈ 𝓝 p₀) :
    ∃ O : Set F, ∃ W : Set E, ∃ g : E → F, IsOpen O ∧ p₀ ∈ O ∧ O ⊆ G ∧ IsOpen W ∧
      Set.MapsTo f O W ∧ Set.MapsTo g W O ∧ (∀ p ∈ O, g (f p) = p) ∧ (∀ y ∈ W, f (g y) = y) ∧
      ContDiffOn ℝ ∞ g W ∧ ∀ p ∈ O, Function.Bijective (fderiv ℝ f p) := by
  sorry

end FiniteEnergyPlane
