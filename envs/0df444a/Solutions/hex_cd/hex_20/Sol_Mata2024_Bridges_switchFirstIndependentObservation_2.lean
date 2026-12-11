-- Prove2me | solution 2 for Mata2024.Bridges.switchFirstIndependentObservation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:42:17.423842+00:00
-- url     : https://prove2.me/submissions/3c6d1d77-e87f-44d5-8434-3710795105ea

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
  obtain ⟨-, hEm, h3, h4, -, -, hae, h8, -, -, -, h12, -⟩ := hS
  obtain ⟨-, hPm, -, hex, hr⟩ := h3 i
  haveI := hPm
  refine ⟨?_, fun t => ?_⟩
  · have hind := (h12 i).2.2.2
    have h1 : MeasurableSpace.comap (S.hold 0) inferInstance ≤
        MeasurableSpace.comap (fun ω => (fun n => S.state n ω, fun n => S.hold n ω)) inferInstance := by
      rintro s ⟨u, hu, rfl⟩
      exact ⟨_, ((measurable_pi_apply 0).comp measurable_snd) hu, rfl⟩
    have h2 : MeasurableSpace.comap (S.driver (0,i)) inferInstance ≤
        MeasurableSpace.comap (fun ω => (fun a => S.driver a ω, fun a => S.mark a ω)) inferInstance := by
      rintro s ⟨u, hu, rfl⟩
      exact ⟨_, ((measurable_pi_apply (0,i)).comp measurable_fst) hu, rfl⟩
    exact indep_of_indep_of_le hind.symm h1 h2
  · have hsplit : {ω | t < S.hold 0 ω} =ᵐ[S.Pmap i] ⋃ k ∈ Finset.univ.filter (fun j => j ≠ i),
        {ω | chainHistory S 0 ω ∈ univ ∧ S.state 0 ω = i ∧ S.state (0+1) ω = k ∧ t < S.hold 0 ω} := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [hae i] with ω hω
      have hn : S.state 1 ω ≠ i := by
        have := (hω.2.1 0).2
        rw [hω.1] at this
        exact this
      simp only [mem_setOf_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_univ,
        exists_prop]
      constructor
      · intro h
        exact ⟨S.state 1 ω, hn, hω.1, rfl, h⟩
      · rintro ⟨k, -, -, -, h⟩
        exact h
    rw [measure_congr hsplit, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl (fun k hk =>
        h8 i 0 i k (Finset.mem_filter.mp hk).2.symm t univ MeasurableSet.univ)]
      have hS0 : S.Pmap i {ω | chainHistory S 0 ω ∈ univ ∧ S.state 0 ω = i} = 1 := by
        rw [← measure_univ (μ := S.Pmap i)]
        apply measure_congr
        rw [Filter.eventuallyEq_set]
        filter_upwards [hae i] with ω hω
        simp [hω.1]
      rw [hS0]
      simp only [one_mul]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => mul_nonneg
        (div_nonneg ((hr k (Finset.mem_filter.mp hk).2.symm).1) hex.le) (Real.exp_pos _).le)]
      congr 1
      rw [← Finset.sum_mul, ← Finset.sum_div,
        show (∑ k ∈ Finset.univ.filter (fun j => j ≠ i), S.rate i k) = exitRate S i from rfl,
        div_self hex.ne', one_mul]
    · intro k _ l _ hkl
      exact Set.disjoint_left.mpr (fun ω h1 h2 => hkl (h1.2.2.1.symm.trans h2.2.2.1))
    · intro k _
      exact MeasurableSet.univ.inter (((h4 0).1 (hEm {i})).inter (((h4 1).1 (hEm {k})).inter
        (measurableSet_lt (f := fun _ : Ω => t) (g := S.hold 0) measurable_const (h4 0).2)))
