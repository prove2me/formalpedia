-- Prove2me | Theorems.hex_32.hex_d4.Thm_OAI_DirectionalTransience_actual_finite_stage_estimate
-- name    : OAI.DirectionalTransience.actual_finite_stage_estimate
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T23:57:07.715734+00:00
-- url     : https://prove2.me/theorems/32d4bd76-1111-4897-81c9-f8c2301a2ed6
-- title:
--   OAI.DirectionalTransience.actual_finite_stage_estimate: intermediate lemma from OpenAI, Directional transience implies ballisticity
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DirectionalTransience.directional_transience_implies_ballisticity`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Directional transience implies ballisticity*, OpenAI Math Release, September 23, 2026, result family 220, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.DirectionalTransience.actual_finite_stage_estimate` of [lean/OAI/Probability/Ballisticity/Estimates/FiniteStage.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/Ballisticity/Estimates/FiniteStage.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.DirectionalTransience`, with `open MeasureTheory ProbabilityTheory Filter`, `open scoped ENNReal NNReal BigOperators Classical`):
--
--   ```lean
--   theorem actual_finite_stage_estimate {d : ℕ} (ν : Measure (Row d)) [IsProbabilityMeasure ν]
--       (hue : UniformElliptic ν) (e f : Direction d) (hef : e.1 ≠ f.1)
--       (htrans : DirectionallyTransient ν (realPosition (step e))) :
--       ∃ (κ : ℝ≥0) (lam Cr lamq Cq A : ℝ), 0 < κ ∧
--         (∀ᵐ p ∂ν, ∀ u, κ ≤ p.1 u) ∧ 0 < lam ∧ lam ≤ 1 ∧ 0 < Cr ∧
--         0 < lamq ∧ lamq ≤ 1 ∧ 0 < Cq ∧ 1 ≤ A ∧
--         ∀ k : ℕ, 2 ≤ k → ∃ C c g₀ g₁ : ℝ, 0 < C ∧ ∃ _ : 0 < c,
--         c ≤ 1 ∧ 0 < g₀ ∧ 0 < g₁ ∧ ∃ s : ℕ, 0 < s ∧
--         ∀ Bstar : ℝ, 0 < Bstar → ∃ W N : ℕ, 0 < W ∧
--         ∀ (n L He H m : ℕ) (a G B q Gminus Gplus : ℝ)
--           (v w : Fin n → ℕ) (Gs : Fin n → ℝ),
--           1 ≤ L → 0 < G → (N:ℝ) ≤ G → 0 < B → B/2 ≤ Bstar →
--           (k:ℝ)*L*Real.log (1/(κ:ℝ)) ≤ B/2 → Real.exp (-Bstar) ≤ q →
--           (2*A*k)*(m:ℝ) ≤ Bstar →
--           (∀ j, W ≤ w j) → (∀ j, 2*cellWidth (w j) m 0 ≤ v j) →
--           (∀ j i, i < m → Gs j ≤ c*cellRadius ν e f C (w j) m i/2) →
--           (∀ h : ℕ, He < h → h ≤ H → ∃ j, v j ≤ h ∧ h ≤ v j+w j ∧ Gminus ≤ Gs j) →
--           (∃ j, v j ≤ H ∧ H ≤ v j+w j ∧ Gplus ≤ Gs j) →
--           Gminus ≤ G/2 →
--           ENNReal.ofReal (Real.exp (-B)) ≤ ENNReal.ofReal q*
--             (ENNReal.ofReal g₀*ENNReal.ofReal g₁*ENNReal.ofReal (Real.exp (-A*k*m))) →
--           ∀ π : BudgetProfile (k:=k) e f a G,
--           environmentLaw ν (stageBadEvent e f H Gminus Gplus π.val (ENNReal.ofReal (Real.exp (-B)))) ≤
--             ENNReal.ofReal ((Real.exp (Cr*k-lam*(B/2)/L)+Cr*k*Real.exp ((B/2)/L)*He /
--               fluctuationScale (independentConditionedPairLaw ν (realPosition (step e)))
--                 (commonIncrementProcess (realPosition (step e)) f 0) (G/(4*L)))^L) +
--             ENNReal.ofReal (Real.exp (Cq*k)*q^lamq) +
--             (n:ℝ≥0∞)*((2:ℝ≥0∞)^(m-1)*ENNReal.ofReal (Real.exp (-2*k*m)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.DirectionalTransience.BudgetProfile`, `OAI.DirectionalTransience.TupleAtHeight`, `OAI.DirectionalTransience.TupleSeparated`, `OAI.DirectionalTransience.commonIncrementProcess`, `OAI.DirectionalTransience.fluctuationScale` and `OAI.DirectionalTransience.independentConditionedPairLaw` (definitions bundle `OAIQ242Bal000` of this split); `OAI.DirectionalTransience.cellWidth` (definitions bundle `OAIQ242Bal001` of this split); `OAI.DirectionalTransience.stageBadEvent` (definitions bundle `OAIQ242Bal002` of this split); `OAI.DirectionalTransience.cellRadius` (definitions bundle `OAIQ242Bal005` of this split); `OAI.DirectionalTransience.Direction`, `OAI.DirectionalTransience.DirectionallyTransient`, `OAI.DirectionalTransience.Environment`, `OAI.DirectionalTransience.Lattice`, `OAI.DirectionalTransience.Path`, `OAI.DirectionalTransience.Row`, `OAI.DirectionalTransience.UniformElliptic`, `OAI.DirectionalTransience.environmentLaw`, `OAI.DirectionalTransience.realPosition` and `OAI.DirectionalTransience.step` (the published bundle `Def_DirectionalBallisticity`).
--
--   **Used by.** The proof of `OAI.DirectionalTransience.operational_constants_exist` of this split imports it.
-- source:
--   OpenAI, Directional transience implies ballisticity, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 220; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Probability/Ballisticity/Estimates/FiniteStage.lean (declaration OAI.DirectionalTransience.actual_finite_stage_estimate)

import Mathlib
import Definitions.hex_c6.hex_a1.Def_DirectionalBallisticity
import Definitions.hex_5b.hex_2c.Def_OAIQ242Bal005

section

attribute [-instance] _root_.OAI.DirectionalTransience.StationaryCompact.discreteOnePoint_countable _root_.OAI.DirectionalTransience.StationaryCompact.discreteOnePoint_firstCountable _root_.OAI.DirectionalTransience.StationaryCompact.discreteOnePoint_secondCountable _root_.OAI.DirectionalTransience.actualArray_borel _root_.OAI.DirectionalTransience.actualArray_compact _root_.OAI.DirectionalTransience.actualArray_metrizable _root_.OAI.DirectionalTransience.actualOccupationRaw_finite _root_.OAI.DirectionalTransience.ambientCurrentWindow_borel _root_.OAI.DirectionalTransience.arrayClassKernel_markov _root_.OAI.DirectionalTransience.coordinateProfile_finite _root_.OAI.DirectionalTransience.currentAnchorKernel_markov _root_.OAI.DirectionalTransience.currentClassKernel_markov _root_.OAI.DirectionalTransience.currentDataProfiles_borel _root_.OAI.DirectionalTransience.currentDataProfiles_compact _root_.OAI.DirectionalTransience.currentDataProfiles_opens _root_.OAI.DirectionalTransience.currentDataProfiles_secondCountable _root_.OAI.DirectionalTransience.currentData_secondCountable _root_.OAI.DirectionalTransience.currentFields_compact _root_.OAI.DirectionalTransience.currentFields_secondCountable _root_.OAI.DirectionalTransience.currentOffsets_secondCountable _root_.OAI.DirectionalTransience.currentProfiles_secondCountable _root_.OAI.DirectionalTransience.currentStoppedProfile_probability _root_.OAI.DirectionalTransience.currentWindowReference_markov _root_.OAI.DirectionalTransience.currentWindow_borel _root_.OAI.DirectionalTransience.currentWindow_compact _root_.OAI.DirectionalTransience.currentWindow_opens _root_.OAI.DirectionalTransience.currentWindow_secondCountable _root_.OAI.DirectionalTransience.enat_borel _root_.OAI.DirectionalTransience.episodeAuxiliaryLaw_probability _root_.OAI.DirectionalTransience.episodeInputLaw_finite _root_.OAI.DirectionalTransience.episodeProfile_probability _root_.OAI.DirectionalTransience.globalEndpointProfile_probability _root_.OAI.DirectionalTransience.globalEpisodeAnchors_markov _root_.OAI.DirectionalTransience.globalHorizontalProfile_probability _root_.OAI.DirectionalTransience.horizontalOnePoint_borel _root_.OAI.DirectionalTransience.horizontalOnePoint_measurable _root_.OAI.DirectionalTransience.instCountableHorizontalLayer _root_.OAI.DirectionalTransience.instMeasurableSingletonClassHorizontalLayer _root_.OAI.DirectionalTransience.instMeasurableSpaceHorizontalLayer _root_.OAI.DirectionalTransience.row_compact _root_.OAI.DirectionalTransience.row_standardBorel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Classical
namespace DirectionalTransience

theorem actual_finite_stage_estimate {d : ℕ} (ν : Measure (Row d)) [IsProbabilityMeasure ν]
    (hue : UniformElliptic ν) (e f : Direction d) (hef : e.1 ≠ f.1)
    (htrans : DirectionallyTransient ν (realPosition (step e))) :
    ∃ (κ : ℝ≥0) (lam Cr lamq Cq A : ℝ), 0 < κ ∧
      (∀ᵐ p ∂ν, ∀ u, κ ≤ p.1 u) ∧ 0 < lam ∧ lam ≤ 1 ∧ 0 < Cr ∧
      0 < lamq ∧ lamq ≤ 1 ∧ 0 < Cq ∧ 1 ≤ A ∧
      ∀ k : ℕ, 2 ≤ k → ∃ C c g₀ g₁ : ℝ, 0 < C ∧ ∃ _ : 0 < c,
      c ≤ 1 ∧ 0 < g₀ ∧ 0 < g₁ ∧ ∃ s : ℕ, 0 < s ∧
      ∀ Bstar : ℝ, 0 < Bstar → ∃ W N : ℕ, 0 < W ∧
      ∀ (n L He H m : ℕ) (a G B q Gminus Gplus : ℝ)
        (v w : Fin n → ℕ) (Gs : Fin n → ℝ),
        1 ≤ L → 0 < G → (N:ℝ) ≤ G → 0 < B → B/2 ≤ Bstar →
        (k:ℝ)*L*Real.log (1/(κ:ℝ)) ≤ B/2 → Real.exp (-Bstar) ≤ q →
        (2*A*k)*(m:ℝ) ≤ Bstar →
        (∀ j, W ≤ w j) → (∀ j, 2*cellWidth (w j) m 0 ≤ v j) →
        (∀ j i, i < m → Gs j ≤ c*cellRadius ν e f C (w j) m i/2) →
        (∀ h : ℕ, He < h → h ≤ H → ∃ j, v j ≤ h ∧ h ≤ v j+w j ∧ Gminus ≤ Gs j) →
        (∃ j, v j ≤ H ∧ H ≤ v j+w j ∧ Gplus ≤ Gs j) →
        Gminus ≤ G/2 →
        ENNReal.ofReal (Real.exp (-B)) ≤ ENNReal.ofReal q*
          (ENNReal.ofReal g₀*ENNReal.ofReal g₁*ENNReal.ofReal (Real.exp (-A*k*m))) →
        ∀ π : BudgetProfile (k:=k) e f a G,
        environmentLaw ν (stageBadEvent e f H Gminus Gplus π.val (ENNReal.ofReal (Real.exp (-B)))) ≤
          ENNReal.ofReal ((Real.exp (Cr*k-lam*(B/2)/L)+Cr*k*Real.exp ((B/2)/L)*He /
            fluctuationScale (independentConditionedPairLaw ν (realPosition (step e)))
              (commonIncrementProcess (realPosition (step e)) f 0) (G/(4*L)))^L) +
          ENNReal.ofReal (Real.exp (Cq*k)*q^lamq) +
          (n:ℝ≥0∞)*((2:ℝ≥0∞)^(m-1)*ENNReal.ofReal (Real.exp (-2*k*m))) := by
  sorry

end DirectionalTransience

end

end OAI
end
