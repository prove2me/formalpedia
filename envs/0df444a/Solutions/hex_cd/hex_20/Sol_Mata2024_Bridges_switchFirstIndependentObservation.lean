-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstIndependentObservation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:10:19.387511+00:00
-- url     : https://prove2.me/submissions/2f4acb44-2baa-476e-bd3a-b92b4a3d5680

import Theorems.hex_51.hex_58.Thm_Mata2024_Bridges_switchFirstHoldLaw
import Theorems.hex_9b.hex_77.Thm_Mata2024_Bridges_switchTransitionWeightsSum
import Theorems.hex_26.hex_91.Thm_Mata2024_Bridges_finiteStateIntegralPartition
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    IndepFun (S.hold 0) (S.driver (0,i)) (S.Pmap i) ∧
      ∀ t : ℝ≥0, S.Pmap i {ω | t < S.hold 0 ω} =
        ENNReal.ofReal (Real.exp (-exitRate S i*(t:ℝ))) := by
  have H := hS
  obtain ⟨_,hE,_,hZ,_,_,hp,_,_,_,_,hI,_⟩ := H
  let P := S.Pmap i
  have hr : 0 < exitRate S i := (hS.2.2.1 i).2.2.2.1
  refine ⟨?_,fun t => ?_⟩
  · have H : IndepFun (fun ω => (fun a => S.driver a ω,fun a => S.mark a ω))
        (fun ω => (fun n => S.state n ω,fun n => S.hold n ω)) P := (hI i).2.2.2
    exact H.symm.comp ((measurable_pi_apply 0).comp measurable_snd)
      ((measurable_pi_apply (0,i)).comp measurable_fst)
  let A : Set Ω := {ω | t < S.hold 0 ω}
  let B (j : E) : Set Ω := {ω | S.state 1 ω = j}
  let c (j : E) := ENNReal.ofReal (S.rate i j/exitRate S i)
  let d := ENNReal.ofReal (Real.exp (-exitRate S i*(t:ℝ)))
  have hmA : MeasurableSet A := measurableSet_lt measurable_const (hZ 0).2
  have hmB (j : E) : MeasurableSet (B j) := (hE {j}).preimage (hZ 1).1
  have hNull : P (B i) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp i] with ω ho hω
    exact (ho.2.1 0).2 (hω.trans ho.1.symm)
  have he (j : E) (hj : j ≠ i) : P (A ∩ B j) = c j*d := by
    have H := (Mata2024.Bridges.switchFirstHoldLaw S hS i j hj.symm).1 t
    have hPos := div_nonneg (((hS.2.2.1 i).2.2.2.2 j hj.symm).1) hr.le
    rw [ENNReal.ofReal_mul hPos] at H
    have eq : A ∩ B j = {ω | S.state 1 ω = j ∧ t < S.hold 0 ω} := by
      ext ω
      exact and_comm
    rw [eq]
    exact H
  have H := Mata2024.Bridges.finiteStateIntegralPartition P (S.state 1) hmB (A.indicator (fun _ => 1))
  change (∫⁻ ω,A.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P) =
    ∑ j : E,∫⁻ ω in B j,A.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P at H
  simp_rw [lintegral_indicator hmA,lintegral_const,Measure.restrict_apply_univ,one_mul,
    Measure.restrict_apply hmA] at H
  change P A = d
  rw [H]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),P (A∩ B j) = ∑ j : E,P (A∩B j) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have h : j=i := by
      by_contra hh
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    subst j
    exact measure_mono_null inter_subset_right hNull
  rw [← hsum,Finset.sum_congr rfl (fun j hj => he j (Finset.mem_filter.mp hj).2),
    ← Finset.sum_mul,Mata2024.Bridges.switchTransitionWeightsSum S hS i,one_mul]
