-- Prove2me | Theorems.hex_09.hex_c3.Thm_RiskBasedADL_stressed_perturbation_optimal
-- name    : RiskBasedADL.stressed_perturbation_optimal
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:03.596985+00:00
-- url     : https://prove2.me/theorems/09c3e9fd-20df-5e6b-9e78-48c9b2fccf8d
-- title:
--   Proposition A.18 — redistributing between stressed accounts preserves CVaR optimality (a continuum of optimizers)
-- statement:
--   Under Assumptions 2.1–2.3 and $\beta\in(0,1)$:
--   1. For feasible $x$, $\bar p_i(x_i)=p_\beta$ iff $\ell_i(x_i)\ge\ell_\beta$, where $\ell_\beta=+\infty$ when $p_\beta\le p_\tau$. This identifies the two descriptions of the stressed set $D(x)$.
--   2. Let $x^\star$ solve (9), let $i\neq j$ be in $D(x^\star)$, and let $\varepsilon_0>0$. Suppose that for every $\varepsilon\in[-\varepsilon_0,\varepsilon_0]$ the point $x^\star(\varepsilon)$ (add $\varepsilon$ to coordinate $i$, subtract it from $j$) is feasible with $i,j\in D(x^\star(\varepsilon))$. Then every $x^\star(\varepsilon)$ solves (9). These optimizers form the nondegenerate segment between $x^\star(-\varepsilon_0)\ne x^\star(\varepsilon_0)$, so the optimizer set contains a continuum.
--
--   Differences from the source:
--   - reading: "the set of optimizers contains a continuum" → every x⋆(ε), |ε| ≤ ε₀, is optimal, and x⋆(−ε₀) ≠ x⋆(ε₀); reason: the optimal points x⋆(ε) form the segment between these two distinct endpoints
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition A.18, p. 57

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions

open MeasureTheory

namespace RiskBasedADL

/-- **Proposition A.18** (arXiv:2603.15963v2, Proposition A.18, p. 57). The stressed set of a feasible allocation
is `D(x) = {i : p̄ᵢ(xᵢ) = p_β} = {i : ℓᵢ(xᵢ) ≥ ℓ_β}`. Let `x⋆` be an optimizer of (9). Suppose there
are `i ≠ j` in `D(x⋆)` and `ε₀ > 0` such that for all `ε ∈ [−ε₀, ε₀]` the perturbed point `x⋆(ε)`
(`x⋆ᵢ + ε`, `x⋆ⱼ − ε`, other coordinates unchanged) is feasible and `i, j ∈ D(x⋆(ε))`. Then
`x⋆(ε)` is optimal for every `ε ∈ [−ε₀, ε₀]`, and the set of optimizers contains a continuum.

**Formalization Note** The first conjunct is the identity of the two descriptions of `D(x)` for
feasible `x` (with `ℓ_β = +∞` when `p_β ≤ pτ`). "Contains a continuum" is stated as: the optimal
points `x⋆(ε)` form the segment from `x⋆(−ε₀)` to `x⋆(ε₀)`, and these endpoints differ.
Assumptions 2.1–2.3 and `β ∈ (0, 1)` are the standing assumptions of Section A.5. -/
theorem stressed_perturbation_optimal {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) :
    (∀ x ∈ M.feasible, ∀ i,
      M.pbar P pT β i (x i) = ((pBeta P pT β : ℝ) : EReal) ↔ M.InStressed P pT β i (x i)) ∧
    ∀ xs : Fin n → ℝ, M.SolvesCVaR P pT β xs → ∀ i j : Fin n, i ≠ j →
      M.InStressed P pT β i (xs i) → M.InStressed P pT β j (xs j) → ∀ ε₀ : ℝ, 0 < ε₀ →
      (∀ ε ∈ Set.Icc (-ε₀) ε₀, SingleAssetModel.perturb xs i j ε ∈ M.feasible ∧
        M.InStressed P pT β i (SingleAssetModel.perturb xs i j ε i) ∧ M.InStressed P pT β j (SingleAssetModel.perturb xs i j ε j)) →
      (∀ ε ∈ Set.Icc (-ε₀) ε₀, M.SolvesCVaR P pT β (SingleAssetModel.perturb xs i j ε)) ∧
        SingleAssetModel.perturb xs i j (-ε₀) ≠ SingleAssetModel.perturb xs i j ε₀ := by sorry

end RiskBasedADL
