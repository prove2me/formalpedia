-- Prove2me | Theorems.hex_05.hex_42.Thm_FiniteEnergyPlane_exists_contDiffOn_paramInverse_of_bijective_fderiv
-- name    : FiniteEnergyPlane.exists_contDiffOn_paramInverse_of_bijective_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-07T18:42:02.70572+00:00
-- url     : https://prove2.me/theorems/0542b032-b8b0-5db0-ad02-93d282a10d92
-- title:
--   Uniform smooth inverse of a family of maps with bijective derivative at the origin
-- statement:
--   Let $E$, $F$ be finite-dimensional real normed spaces and $\Theta:E\times F\to E$ smooth. Let $S\subseteq E$ be compact and $N\supseteq S$ open, with $\Theta(x,0)=x$ for every $x\in N$, and suppose that for every $x\in S$ the derivative at $0$ of $v\mapsto\Theta(x,v)$ is a bijection $F\to E$.
--
--   Then there are $r>0$, $\eta>0$, $L\ge0$, an open set $W\subseteq E\times E$ and a map $\psi:E\times E\to F$, smooth on $W$, such that:
--   1. for $x\in S$ and $y\in E$ with $\|y-x\|<\eta$: $(x,y)\in W$, $\Theta(x,\psi(x,y))=y$, $\|\psi(x,y)\|\le L\|y-x\|$, and $\|D\psi(x,y)(a,b)\|\le L\,(\|y-x\|\,\|a\|+\|b-a\|)$ for all $a,b\in E$;
--   2. for $x\in S$ and $v\in F$ with $\|v\|<r$: $\psi(x,\Theta(x,v))=v$.
--
--   Role: a smooth inverse of the family of maps $v\mapsto\Theta(x,v)$, uniform in the parameter $x$ near a compact set, with linear control of the inverse and of its derivative near the diagonal. Used to write maps close to a reference map in a family of local charts.
--
--   **Formalization Note** $D\psi(x,y)$ is `fderiv ℝ ψ (x, y)` applied to the pair `(a, b)`; norms on $E$ are the given norms, and the hypothesis on the derivative is `Function.Bijective (fderiv ℝ (fun v => Θ (x, v)) 0)`.
-- source:
--   Standard; cf. S. Lang, Real and Functional Analysis, 3rd ed., Springer 1993, Ch. XIV

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- Smooth inverse of a family of maps `v ↦ Θ (x, v)` with `Θ (x, 0) = x`, uniformly for `x` in a
compact set. Let `E`, `F` be finite-dimensional real normed spaces, `Θ : E × F → E` smooth, `S ⊆ E`
compact and `N ⊇ S` open with `Θ (x, 0) = x` for `x ∈ N`, and suppose the derivative of `v ↦ Θ (x, v)`
at `0` is bijective for every `x ∈ S`. Then there are `r, η > 0`, `L ≥ 0`, an open `W ⊆ E × E` and
`ψ : E × E → F` smooth on `W` such that for `x ∈ S` and `‖y - x‖ < η`: `(x, y) ∈ W`,
`Θ (x, ψ (x, y)) = y`, `‖ψ (x, y)‖ ≤ L ‖y - x‖` and `‖Dψ (x, y) (a, b)‖ ≤ L (‖y - x‖ ‖a‖ + ‖b - a‖)`;
and `ψ (x, Θ (x, v)) = v` for `x ∈ S` and `‖v‖ < r`. -/
theorem exists_contDiffOn_paramInverse_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (Θ : E × F → E) (hΘ : ContDiff ℝ ∞ Θ) (S : Set E) (hS : IsCompact S)
    (N : Set E) (hN : IsOpen N) (hSN : S ⊆ N) (hΘ0 : ∀ x ∈ N, Θ (x, 0) = x)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ (fun v => Θ (x, v)) 0)) :
    ∃ (r η L : ℝ) (ψ : E × E → F) (W : Set (E × E)), 0 < r ∧ 0 < η ∧ 0 ≤ L ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ ψ W ∧
      (∀ x ∈ S, ∀ y : E, ‖y - x‖ < η → (x, y) ∈ W ∧ Θ (x, ψ (x, y)) = y ∧
        ‖ψ (x, y)‖ ≤ L * ‖y - x‖ ∧
        ∀ a b : E, ‖fderiv ℝ ψ (x, y) (a, b)‖ ≤ L * (‖y - x‖ * ‖a‖ + ‖b - a‖)) ∧
      ∀ x ∈ S, ∀ v : F, ‖v‖ < r → ψ (x, Θ (x, v)) = v := by
  sorry

end FiniteEnergyPlane
