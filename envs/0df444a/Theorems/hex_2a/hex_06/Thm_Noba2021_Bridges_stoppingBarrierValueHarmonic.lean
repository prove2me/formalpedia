-- Prove2me | Theorems.hex_2a.hex_06.Thm_Noba2021_Bridges_stoppingBarrierValueHarmonic
-- name    : Noba2021.Bridges.stoppingBarrierValueHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:25:14.671841+00:00
-- url     : https://prove2.me/theorems/2a06bb8f-5639-52ba-a0da-1b4654ef7853
-- title:
--   Exact double-barrier payoff harmonicity up to any silent stop
-- statement:
--   Convert the strong Markov discount identities for the actual dividend and injection cash to the signed real barrier payoff.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_a9.Thm_Noba2021_Bridges_stoppingBarrierCashHarmonic
import Theorems.hex_0f.hex_27.Thm_Noba2021_Bridges_canonicalBarrierCashMatchesModel
import Theorems.hex_15.hex_ec.Thm_Noba2021_Bridges_finiteCashDisintegrationToReal
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppingBarrierValueHarmonic {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (a q x β : ℝ) (ha : 0 < a) (hq : 0 < q)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (hBefore : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t:WithTop ℝ≥0)<τ ω → x+M.X t ω∈Icc 0 a)
    (hValue : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      τ ω=(s:WithTop ℝ≥0) → U ω=x+M.X s ω) :
    Integrable (fun ω => disc q (τ ω)*v M q β a (U ω)) P ∧
    v M q β a x = ∫ ω, disc q (τ ω)*v M q β a (U ω) ∂P := by sorry
