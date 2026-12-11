-- Prove2me | solution 1 for Mata2024.Bridges.adaptedMAPVersionAt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:51.305924+00:00
-- url     : https://prove2.me/submissions/ad598329-024a-46c3-9071-8597e76c000a

import Theorems.hex_9a.hex_7c.Thm_Mata2024_Bridges_completedMAPEventCongruence
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E V : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace V] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) (A B : Ω→V) (hA : Measurable[S.Fmap i t] A)
    (h : A =ᵐ[S.Pmap i] B) :
    Measurable[S.Fmap i t] B := by
  intro s hs
  exact Mata2024.Bridges.completedMAPEventCongruence S hS i t (B ⁻¹' s) (A ⁻¹' s)
    (hA hs) (h.mono (fun ω hw => by simp only [mem_preimage,hw]))
