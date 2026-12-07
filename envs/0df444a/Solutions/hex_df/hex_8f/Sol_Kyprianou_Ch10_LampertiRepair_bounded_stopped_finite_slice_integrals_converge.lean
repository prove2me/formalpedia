-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.bounded_stopped_finite_slice_integrals_converge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:09:45.149783+00:00
-- url     : https://prove2.me/submissions/c10e7bfe-708f-4640-9d82-4d94f29efba8

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (θ : Ω → Mass) (hθ : ∀ n : ℕ, MeasurableSet {w | θ w ≤ (n : Mass)})
    (A : Set Ω) (hA : MeasurableSet A)
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hX : ∀ n, Integrable (X n) P)
    (B : ℝ) (hB : 0 ≤ B)
    (hDom : ∀ᵐ w ∂P, ∀ n, ‖X n w‖ ≤ B)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => X n w) atTop (𝓝 (Z w))) :
    Tendsto (fun n : ℕ => ∫ w in A ∩ {w | θ w ≤ (n : Mass)}, X n w ∂P) atTop
      (𝓝 (∫ w in A ∩ {w | θ w ≠ ⊤}, Z w ∂P)) := by
  let A₀ := A ∩ {w | θ w ≠ ⊤}
  let Aₙ (n : ℕ) := A ∩ {w | θ w ≤ (n : Mass)}
  have hAn (n : ℕ) : MeasurableSet (Aₙ n) := hA.inter (hθ n)
  have hUnion : {w | θ w ≠ ⊤} = ⋃ n : ℕ, {w | θ w ≤ (n : Mass)} := by
    ext w
    constructor
    · intro hw
      obtain ⟨n,hn⟩ := exists_nat_ge (θ w).toNNReal
      refine mem_iUnion.mpr ⟨n,?_⟩
      have H := ENNReal.coe_le_coe.mpr (show (θ w).toNNReal ≤ (n : Time) from hn)
      rw [ENNReal.coe_toNNReal hw] at H
      exact H
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hn
  have hA0 : MeasurableSet A₀ := hA.inter (by rw [hUnion]; exact MeasurableSet.iUnion hθ)
  have hF : Tendsto (fun n => ∫ w, (Aₙ n).indicator (X n) w ∂P) atTop
      (𝓝 (∫ w, A₀.indicator Z w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n =>
      ((hX n).indicator (hAn n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [hDom] with w hw
      by_cases h : w ∈ Aₙ n
      · simpa only [indicator_of_mem h] using hw n
      · simp [indicator_of_notMem h,hB]
    · filter_upwards [hLim] with w hw
      by_cases h : w ∈ A₀
      · have hMem : ∀ᶠ n : ℕ in atTop, w ∈ Aₙ n := by
          obtain ⟨k,hk⟩ := mem_iUnion.mp (show w ∈ ⋃ n : ℕ, {w | θ w ≤ (n : Mass)} from hUnion ▸ h.2)
          filter_upwards [eventually_ge_atTop k] with n hn
          exact ⟨h.1,(show θ w ≤ (k : Mass) from hk).trans (Nat.cast_le.mpr hn)⟩
        rw [indicator_of_mem h]
        apply hw.congr'
        exact hMem.mono (fun n hn => (indicator_of_mem hn (X n)).symm)
      · have hn (n : ℕ) : w ∉ Aₙ n := fun hw' =>
          h ⟨hw'.1,ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hw'.2⟩
        simp only [indicator_of_notMem h,indicator_of_notMem (hn _)]
        exact tendsto_const_nhds
  simpa only [integral_indicator (hAn _),integral_indicator hA0] using hF
