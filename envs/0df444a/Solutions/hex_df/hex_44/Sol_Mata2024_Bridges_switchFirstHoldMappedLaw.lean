-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstHoldMappedLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:46:37.627153+00:00
-- url     : https://prove2.me/submissions/52ff87b5-29b9-41d2-ab9b-c71a47b0e11d

import Theorems.hex_51.hex_58.Thm_Mata2024_Bridges_switchFirstHoldLaw
import Theorems.hex_80.hex_fa.Thm_Mata2024_Bridges_scaledExponentialFromTails
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (hij : i ≠ j) :
    let B : Set Ω := {ω | S.state 1 ω = j}
    ((S.Pmap i).restrict B).map (S.hold 0) =
      ENNReal.ofReal (S.rate i j / exitRate S i) •
        (expMeasure (exitRate S i)).map Real.toNNReal := by
  dsimp only
  let P := S.Pmap i
  letI : IsProbabilityMeasure P := (hS.2.2.1 i).2.1
  let B : Set Ω := {ω | S.state 1 ω = j}
  let T (ω : Ω) : ℝ := S.hold 0 ω
  let μ := (P.restrict B).map T
  let h := exitRate S i
  let c := ENNReal.ofReal (S.rate i j / h)
  have hc : 0 ≤ S.rate i j / h := div_nonneg (((hS.2.2.1 i).2.2.2.2 j hij).1)
    (hS.2.2.1 i).2.2.2.1.le
  have hm : Measurable T := measurable_coe_nnreal_real.comp (hS.2.2.2.1 0).2
  obtain ⟨H,hB⟩ := Mata2024.Bridges.switchFirstHoldLaw S hS i j hij
  have hmass : μ univ = c := by
    unfold μ
    rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    exact hB
  have ht (t : ℝ) (ht : 0 ≤ t) : μ (Ioi t) = μ univ * ENNReal.ofReal (Real.exp (-h*t)) := by
    have H₀ : T ⁻¹' Ioi t ∩ B = {ω | S.state 1 ω = j ∧ t.toNNReal < S.hold 0 ω} := by
      ext ω
      have he : t < (S.hold 0 ω:ℝ) ↔ t.toNNReal < S.hold 0 ω := by
        simpa only [← NNReal.coe_lt_coe,Real.coe_toNNReal _ ht]
      change ((t < (S.hold 0 ω:ℝ)) ∧ S.state 1 ω = j) ↔ _
      rw [he]
      exact and_comm
    unfold μ
    rw [Measure.map_apply hm measurableSet_Ioi,Measure.restrict_apply (measurableSet_Ioi.preimage hm),
      H₀,H,Real.coe_toNNReal _ ht,ENNReal.ofReal_mul hc]
    change c*_ = μ univ*_
    rw [hmass]
  have hL := Mata2024.Bridges.scaledExponentialFromTails μ h (hS.2.2.1 i).2.2.2.1 ht
  rw [hmass] at hL
  have hN := congrArg (Measure.map Real.toNNReal) hL
  unfold μ at hN
  rw [Measure.map_map measurable_real_toNNReal hm,Measure.map_smul] at hN
  simpa only [T,Function.comp_def,Real.toNNReal_coe] using hN
