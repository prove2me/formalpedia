-- Prove2me | Theorems.hex_1b.hex_e1.Thm_SFTvsICL_lemma_d_2
-- name    : SFTvsICL.lemma_d_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:26.373177+00:00
-- url     : https://prove2.me/theorems/1be1259e-a1ed-5d78-a18a-7eac11c2544e
-- title:
--   Lemma D.2 — no-crossing: best-response demand is decreasing in congestion
-- statement:
--   In the game of Theorem 4.1, for every type $t\in\mathcal T$ and $0\le R_1<R_2$, let $D(t,R)=\{R_a\tilde N:(a,\tilde N)\in BR(t,R)\}$. Then $\sup D(t,R_2)\le\inf D(t,R_1)$.
--
--   Differences from the source:
--   - encoding: sup D(t, R₂) ≤ inf D(t, R₁) → every element of D(t, R₂) is ≤ every element of D(t, R₁); reason: the extended-real sup/inf inequality (with sup ∅ = −∞, inf ∅ = +∞) is exactly this
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: errors (4.1) with E_SFT(t, Ñ) → +∞ as Ñ ↓ 0 when d > r (pp. 16–17) → EReal-valued errors err41 with E_SFT(t, 0) = ⊤ when r < d (and rζ when r = d, where the term 2(d − r)σ̃²/Ñ^α vanishes); reason: the limit value at Ñ = 0; the errors agree with (4.1) for every Ñ > 0
--   - encoding: type space T compact with Borel σ-algebra and distribution T (p. 8) → a compact set S of feasible types and a probability measure T on ℝ⁷ (Borel) with T(Sᶜ) = 0 (IsTypeSpace); reason: the same type distributions; S carries T
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Lemma D.2, p. 49

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Lemma D.2** (arXiv:2607.14371v1, p. 49). In the game of Theorem 4.1, for each type `t ∈ T`
and `0 ≤ R₁ < R₂`, with `D(t, R) = {R_a Ñ | (a, Ñ) ∈ BR(t, R)}`: `sup D(t, R₂) ≤ inf D(t, R₁)`,
i.e. every best-response demand at `R₂` is at most every best-response demand at `R₁`. -/
theorem lemma_d_2 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS p : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (hp : 0 < p) (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) :
    ∀ t ∈ S, ∀ R₁ R₂ : ℝ≥0, R₁ < R₂ →
      ∀ x₁ ∈ (game41 α T RI RS p h Set.univ).BR t R₁,
      ∀ x₂ ∈ (game41 α T RI RS p h Set.univ).BR t R₂,
        rates RI RS x₂.1 * (x₂.2 : ℝ) ≤ rates RI RS x₁.1 * (x₁.2 : ℝ) := by sorry

end SFTvsICL
