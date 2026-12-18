-- Prove2me | Theorems.hex_27.hex_e4.Thm_PersuadeLearn_corollary_2
-- name    : PersuadeLearn.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:01:45.150532+00:00
-- url     : https://prove2.me/theorems/27e4a569-7700-5a44-908e-1f3a697f04be
-- title:
--   Corollary 2 — greedy is optimal in two periods
-- statement:
--   Let $\sigma$ represent the random walk on $\Gamma$, $\mu\in\Delta^*(\Gamma)$, $\nu$ the greedy measure of $\mu$, $0<\delta\le1/D(\Gamma)$, and $\nu_\alpha$ an interval measure of $\mu$ of mass $\alpha$. Then $\alpha+\delta g(\sigma\circ(\mu-\nu_\alpha))\le g(\mu)+\delta g(\sigma\circ(\mu-\nu))$.
--
--   Differences from the source:
--   - generalization: D(Γ) of (5) after renaming indices so that l ∈ (z_0, z_1] → index-free D(Γ): supremum over j with j − 1 ∈ Z and z_j < l, in [1, ∞]; reason: under the normalization j ≤ 0 ⟺ z_j < l, so it is the paper's D; grids without points on both sides of l are also covered
--   - reading: empty supremum in (5) (e.g. a = 0) → D = 1; reason: the supremum is empty there; D ≥ 1 is stated on p. 19
--   - encoding: δ ≤ 1/D(Γ), δ > 0 → 0 < δ and ENNReal.ofReal δ ≤ D(Γ)⁻¹ with D(Γ) ∈ [1, ∞]; reason: no junk value for an unbounded supremum
--   - encoding: random-walk kernel σ defined on Γ → any probability kernel on [0,1] with the random-walk values on Γ; reason: the walk never leaves Γ, so nothing depends on the values off Γ
--   - encoding: α ≤ g(μ) and ν_α the unique interval measure of mass α → ν_α any interval measure of mass α; reason: an interval measure is feasible, so α ≤ g(μ) is implied; uniqueness is Lemma 5
--   - encoding: g(μ) := |ν| for the greedy measure ν of μ (p. 26) → g(μ) := sup{|λ| : λ ≤ μ, ∫x dλ ≥ l·|λ|}; reason: the greedy measure has maximal mass among feasible sub-measures (p. 12), so the two agree for every finite μ
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Corollary 2, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
import Definitions.hex_95.hex_b3.Def_PersuadeLearn_GridD
import Definitions.hex_45.hex_29.Def_PersuadeLearn_DeltaStar

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Corollary 2 (arXiv:2407.13964v1, Corollary 2, p. 28 (PDF 28)). For every `μ ∈ Δ*(Γ)`, every
`α ≤ g(μ)` and every `δ ≤ 1/D`,
`α + δ g(σ ∘ (μ − ν_α)) ≤ g(μ) + δ g(σ ∘ (μ − ν))`, where `ν` is the greedy measure of `μ` and
`ν_α ≤ μ` the measure of the (unique) interval policy for `μ` of mass `α`.

**Formalization Note.** `ν_α` is any interval measure of `μ` of mass `α` (it is unique by
Lemma 5; `α = 0` gives `ν_0 = 0`). The source's `0 ≤ α ≤ g(μ)` is implied (an interval measure
is a feasible sub-measure, so its mass is at most `g(μ)`) and is not repeated. `δ > 0` and `δ ≤ 1/D(Γ)` as in
Lemma 12. -/
theorem corollary_2 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (Γ : Grid) (hΓ : Γ.WF)
    (σ : Kernel Belief Belief) (hσ : IsRandomWalkKernel Γ σ) (μ : Measure Belief)
    (hμ : DeltaStar Γ μ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : ENNReal.ofReal δ ≤ (gridD Γ l)⁻¹)
    (α : ℝ) (ν να : Measure Belief)
    (hν : IsGreedyMeasure l μ ν) (hνα : IsIntervalMeasure l μ να) (hmass : mass να = α) :
    α + δ * greedyMass l ((μ - να).bind σ) ≤
      greedyMass l μ + δ * greedyMass l ((μ - ν).bind σ) := by sorry

end PersuadeLearn
