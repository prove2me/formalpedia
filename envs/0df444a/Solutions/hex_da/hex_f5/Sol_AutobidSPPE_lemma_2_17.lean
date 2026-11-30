-- Prove2me | solution 1 for AutobidSPPE.lemma_2_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:34:30.404321+00:00
-- url     : https://prove2.me/submissions/7ddf7697-f34c-474e-91ad-4dbb20e2fc96

import Mathlib
import Definitions.hex_07.hex_8e.Def_AutobidSPPE_Lib_Dyn
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) :
    0 < theta vhat ρ τ ∧ theta vhat ρ τ < 1 ∧
    ∀ y ∈ endpointBox vbar ρ,
      weightedError vbar vhat ρ (fun i => y i - τ i * endpointResidual vbar ρ y i) ≤
        theta vhat ρ τ * weightedError vbar vhat ρ y := by
  apply AutobidSPPE.lemma_2_17_core <;> assumption
