-- Prove2me | Theorems.hex_3d.hex_cb.Thm_DaycareSiblings_processing_rule_moments
-- name    : DaycareSiblings.processing_rule_moments
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:15.314044+00:00
-- url     : https://prove2.me/theorems/3dcb638d-8099-56c1-90c7-b0e03f32bd89
-- title:
--   Section 6.2 — unconditional moment inequalities from the processing-rule bounds (corrected: lower moment needs null ties)
-- statement:
--   Let $\mathcal G$ be the σ-algebra of the observed household and facility characteristics. A two-child family has measurable random tuple utilities $u_{f,(d,d')}$ with $u_{f,(\emptyset,\emptyset)}=u_{f,(\bar D(c),\bar D(c'))}$, and random reports satisfying Assumption 2 at every outcome. Let $p^{dd'}_{\Gamma,f}=\Pr(u_{f,(\emptyset,\emptyset)}>u_{f,(d,d')}\mid\mathcal G)$. Then for $d\ne d'$ and every instrument vector $h$ with nonnegative, bounded, $\mathcal G$-measurable components, each component satisfies:
--   - $\mathbb E\big[h\,\{p^{dd'}_{\Gamma,f}-\mathbb 1\{j_f=1,\ d\in L_c,\ d,d'\in L_{c'}\}\}\big]\ge0$, provided the tie $u_{f,(\emptyset,\emptyset)}=u_{f,(d,d')}$ has probability zero. In equation (1) this holds when $(\bar D(c),\bar D(c'))\ne(d,d')$.
--   - $\mathbb E\big[h\,\{1-\mathbb 1\{j_f=0,\ d\in L_c,\ d,d'\in L_{c'}\}-p^{dd'}_{\Gamma,f}\}\big]\ge0$.
--
--   Differences from the source:
--   - correction: the lower moment inequality unconditionally → the lower moment inequality under P(u_{f,(∅,∅)} = u_{f,(d,d′)}) = 0; the upper one unconditionally; reason: same root cause as the Section 6.2 lower bound: with sure ties p = 0 and the moment is negative whenever the report event has positive probability (DISPROOF.md §2); in model (1) the premise holds when (D̄(c), D̄(c′)) ≠ (d, d′)
--   - generalization: tuple utilities of equation (1) → arbitrary measurable random utilities u : Ω → D × D → ℝ; reason: the derivation uses only Assumption 2 and null ties; (1) with random household characteristics is an instance
--   - reading: a nonnegative instrument vector h^{dd′}_f of observed household characteristics; p a probability conditional on those characteristics; inequalities componentwise → a sub-σ-algebra 𝒢 of observables; p = P[𝟙_A | 𝒢]; h : Ω → ι → ℝ with each component 𝒢-measurable, nonnegative and bounded; the conclusion for every component i; reason: the paper's instruments are bounded (indicators, ages divided by five, divided by counts), which makes every expectation finite
--   - encoding: reports L_c, L_{c′}, m_f as random variables → measurable maps into List D (discrete σ-algebra) and ProcessingRule; reason: a random report is a measurable map; measurability makes the indicators integrable
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Processing-rule moment inequalities (Section 6.2), p. 21

import Mathlib
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports

/-!
# Processing-rule moment inequalities (Section 6.2)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Processing-rule moment inequalities (Section 6.2),
p. 21 (PDF 22): "For any nonnegative instrument vector `h^{dd′}_f`, the corresponding unconditional
moment inequalities hold componentwise:
`𝔼[h^{dd′}_f {p^{dd′}_{Γ,f}(ϑ) − 𝕀{j_f=1, d∈L_c, d,d′∈L_{c′}}}] ≥ 0`, and
`𝔼[h^{dd′}_f {1 − 𝕀{j_f=0, d∈L_c, d,d′∈L_{c′}} − p^{dd′}_{Γ,f}(ϑ)}] ≥ 0`."
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- **Processing-rule moment inequalities** (Section 6.2, p. 21).

On a probability space `(Ω, P)` let `𝒢` be the σ-algebra of the observed household and facility
characteristics. A two-child family has random tuple utilities `u_{f,(d,d′)}` (measurable), outside
option `cur = (D̄(c), D̄(c′))` with `u_{f,(∅,∅)} = u_{f,cur}`, and random reports (ROLs `L_c, L_{c′}`,
processing rule `m_f`) satisfying Assumption 2 at every outcome. Let
`p^{dd′}_{Γ,f} = Pr(u_{f,(∅,∅)} > u_{f,(d,d′)} | 𝒢)` (conditional expectation of the indicator).
Then for facilities `d ≠ d′` and every instrument vector `h = (h_i)_i` of nonnegative, bounded,
`𝒢`-measurable components, for every component `i`:
* `𝔼[h_i (p^{dd′}_{Γ,f} − 𝕀{j_f = 1, d ∈ L_c, d, d′ ∈ L_{c′}})] ≥ 0`, provided the tie
  `u_{f,(∅,∅)} = u_{f,(d,d′)}` has probability zero (correction; in the model of equation (1) this
  holds when `(D̄(c), D̄(c′)) ≠ (d, d′)`);
* `𝔼[h_i (1 − 𝕀{j_f = 0, d ∈ L_c, d, d′ ∈ L_{c′}} − p^{dd′}_{Γ,f})] ≥ 0`. -/
theorem processing_rule_moments {Ω D ι : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq D]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (u : Ω → D × D → ℝ) (hu : ∀ δ, Measurable (fun ω => u ω δ)) (cur : D × D)
    (L₁ L₂ : Ω → List D) (m : Ω → ProcessingRule)
    (hL₁ : @Measurable Ω (List D) _ ⊤ L₁) (hL₂ : @Measurable Ω (List D) _ ⊤ L₂)
    (hm : Measurable m)
    (hA2 : ∀ ω, Assumption2 (u ω) cur (L₁ ω) (L₂ ω) (m ω))
    (d d' : D) (hdd' : d ≠ d')
    (h : Ω → ι → ℝ) (hhmeas : ∀ i, Measurable[𝒢] (fun ω => h ω i))
    (hhnonneg : ∀ ω i, 0 ≤ h ω i) (hhbdd : ∀ i, ∃ C : ℝ, ∀ ω, h ω i ≤ C) :
    (P {ω | u ω cur = u ω (d, d')} = 0 →
      ∀ i, 0 ≤ ∫ ω, h ω i *
        ((P[Set.indicator {ω | u ω (d, d') < u ω cur} (fun _ => (1 : ℝ)) | 𝒢]) ω -
          Set.indicator {ω | jointIndicator (m ω) = 1 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω}
            (fun _ => (1 : ℝ)) ω) ∂P) ∧
    ∀ i, 0 ≤ ∫ ω, h ω i *
      (1 - Set.indicator {ω | jointIndicator (m ω) = 0 ∧ d ∈ L₁ ω ∧ d ∈ L₂ ω ∧ d' ∈ L₂ ω}
            (fun _ => (1 : ℝ)) ω -
        (P[Set.indicator {ω | u ω (d, d') < u ω cur} (fun _ => (1 : ℝ)) | 𝒢]) ω) ∂P := by sorry

end DaycareSiblings
