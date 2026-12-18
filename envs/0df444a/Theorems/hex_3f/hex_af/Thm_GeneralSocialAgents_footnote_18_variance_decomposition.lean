-- Prove2me | Theorems.hex_3f.hex_af.Thm_GeneralSocialAgents_footnote_18_variance_decomposition
-- name    : GeneralSocialAgents.footnote_18_variance_decomposition
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:31.708429+00:00
-- url     : https://prove2.me/theorems/3faf6956-e474-5332-ab94-4d85718d08a6
-- title:
--   Footnote 18 — the Λ̂_{s_i} are i.i.d. with Var(Λ̂_s) = Var_π Λ(x) + E_π[V_x/m_x] < ∞
-- statement:
--   Under Assumptions 1–3, with $m_x\ge1$ human responses at every setting: the per-draw estimates $\hat\Lambda_{s_0},\hat\Lambda_{s_1},\dots$ are mutually independent and identically distributed; $V_x<\infty$ for every setting $x$; and each $\hat\Lambda_{s_i}$ has finite variance $\mathrm{Var}(\hat\Lambda_{s_i})=\mathrm{Var}_{x\sim\pi}[\Lambda(x)]+\mathbb E_{x\sim\pi}[V_x/m_x]=\sigma^2$.
--
--   Differences from the source:
--   - reading: S = {s1, …, sn} ⊂ X "randomly sampled from π" (Assumption 1), with n → ∞ over a finite X → settings are an i.i.d. sequence s_0, s_1, … with law π (drawn with replacement); a repeated setting is a new cell with fresh responses; reason: footnote 18 takes "expectation over the i.i.d. draw of the settings"; n → ∞ over a finite X is impossible without replacement
--   - reading: Assumption 2: humans randomly assigned; responses within a setting are independent draws from P(y|s) → the cells (s_i, (y_{i,j})_j) are mutually independent across i, each with law π.bind (x ↦ δ_x ⊗ P(·|x)^{⊗ℕ}) (IsSamplingModel); reason: the proof treats the Λ̂_{s_i} as i.i.d.; this is exactly the independence the proof uses, and nothing stronger
--   - encoding: y_{s,1}, …, y_{s,m_s}, settings s_1, …, s_n, sums from 1 → 0-based indices: responses y_{i,0}, …, y_{i,m(s_i)−1} of an infinite i.i.d. sequence, draws i < n; reason: index shift; the unused responses j ≥ m(s_i) do not enter any estimator
--   - encoding: "i.i.d. … with finite variance Var(Λ̂_s) = … < ∞", "V_x < ∞" → iIndepFun and IdentDistrib of the Λ̂_{s_i}; evariance(r(x,·)) < ∞ under P(·|x) for every x; evariance(Λ̂_{s_i}) < ∞ and variance(Λ̂_{s_i}) = σ²; reason: Mathlib's real variance is the ℝ≥0∞ variance truncated to ℝ (0 when infinite), so finiteness is stated on the ℝ≥0∞ variance
-- source:
--   arXiv:2508.17407v5, footnote 18 (proof of Proposition 1), p. 24 (PDF 25)

import Definitions.hex_a4.hex_31.Def_GeneralSocialAgents_IsSamplingModel

namespace GeneralSocialAgents

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Footnote 18 (proof of Proposition 1), p. 24 (PDF 25): "The random variables `{Λ̂_s}_{s∈S}`
are i.i.d. across settings with finite variance
`Var(Λ̂_s) = Var_{x∼π}[Λ(x)] + E_{x∼π}[(1/m_x) V_x] < ∞` … Because the moment condition in
Assumption 3 guarantees `V_x < ∞` …"
Under Assumptions 1–3 with `m_x ≥ 1`: the `Λ̂_{s_i}` are mutually independent and identically
distributed, every `V_x` is finite, and each `Λ̂_{s_i}` has finite variance equal to `σ²`. -/
theorem footnote_18_variance_decomposition
    {X Y Ω : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : PMF X) (P Q₁ Q₂ : X → PMF Y) (m : X → ℕ) (s : ℕ → Ω → X) (y : ℕ → ℕ → Ω → Y)
    (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (hS : IsSamplingModel μ π P s y) :
    iIndepFun (fun i => LambdaHat Q₁ Q₂ m s y i) μ ∧
    (∀ i, IdentDistrib (LambdaHat Q₁ Q₂ m s y i) (LambdaHat Q₁ Q₂ m s y 0) μ μ) ∧
    (∀ x, evariance (logRatio Q₁ Q₂ x) (P x).toMeasure < ∞) ∧
    (∀ i, evariance (LambdaHat Q₁ Q₂ m s y i) μ < ∞ ∧
      variance (LambdaHat Q₁ Q₂ m s y i) μ = sigmaSq π P Q₁ Q₂ m) := by sorry

end GeneralSocialAgents
