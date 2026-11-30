-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45FiniteStepJumpV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:58:08.661538+00:00
-- url     : https://prove2.me/submissions/1841f043-bc94-4b43-a256-b15caab19114

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal Topology Classical
set_option autoImplicit false

/-- A finite sum of marked steps plus a linear drift has the indicated exact jump. -/
theorem solution {ι : Type} (S : Finset ι) (τ : ι → ℝ) (a : ι → ℝ)
    (b : ℝ) (t : NNReal) (ht : 0 < t) :
    let f : NNReal → ℝ := fun s => b * (s : ℝ) + ∑ i ∈ S, if τ i ≤ (s : ℝ) then a i else 0
    ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) ∧
      f t - l = ∑ i ∈ S, if τ i = (t : ℝ) then a i else 0 := by
  intro f
  let L : ℝ := b * (t : ℝ) + ∑ i ∈ S, if τ i < (t : ℝ) then a i else 0
  have h (i : ι) :
      Tendsto (fun s : NNReal => if τ i ≤ (s : ℝ) then a i else 0)
        (nhdsWithin t (Iio t)) (nhds (if τ i < (t : ℝ) then a i else 0)) := by
    by_cases hi : τ i < (t : ℝ)
    · rw [if_pos hi]
      apply tendsto_const_nhds.congr'
      have hmem : {s : NNReal | τ i < (s : ℝ)} ∈ nhds t :=
        (isOpen_lt continuous_const NNReal.continuous_coe).mem_nhds hi
      filter_upwards [nhdsWithin_le_nhds hmem] with s hs
      exact (if_pos hs.le).symm
    · rw [if_neg hi]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (s : ℝ) < (t : ℝ) := by exact_mod_cast (mem_Iio.mp hs)
      exact (if_neg (not_le.mpr (hs'.trans_le (not_lt.mp hi)))).symm
  refine ⟨L,?_,?_⟩
  · exact ((continuous_const.mul NNReal.continuous_coe).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).add (tendsto_finsetSum S fun i _ => h i)
  · dsimp only [f,L]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (τ i) (t : ℝ) with hlt | heq | hgt
    · simp [hlt.le,hlt,hlt.ne]
    · simp [heq]
    · simp [not_le.mpr hgt,not_lt.mpr hgt.le,hgt.ne.symm]
