-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.bounded_population_prob_as_limit_of_integer_barriers
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:47:41.21476+00:00
-- url     : https://prove2.me/submissions/a4e98fad-694f-4204-b423-dbb545588445

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time) :
    Tendsto (fun n : ℕ => Y.law x {w | populationSup Y w ≤ ((x + n : Time) : Mass)})
      atTop (𝓝 (Y.law x {w | populationSup Y w < ⊤})) := by
  let S : ℕ → Set Ω := fun n => {w | populationSup Y w ≤ ((x + n : Time) : Mass)}
  have hm : Monotone S := by
    intro n m hnm w hw
    change populationSup Y w ≤ ((x+n : Time) : Mass) at hw
    change populationSup Y w ≤ ((x+m : Time) : Mass)
    exact hw.trans (ENNReal.coe_le_coe.mpr (add_le_add_right (Nat.cast_le.mpr hnm) x))
  have hS : ⋃ n, S n = {w | populationSup Y w < ⊤} := by
    ext w
    constructor
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      exact lt_of_le_of_lt (show populationSup Y w ≤ ((x+n : Time) : Mass) from hn)
        ENNReal.coe_lt_top
    · intro hw
      have hf : populationSup Y w ≠ ⊤ := (show populationSup Y w < ⊤ from hw).ne
      obtain ⟨n,hn⟩ := exists_nat_ge (populationSup Y w).toNNReal
      apply mem_iUnion.mpr
      refine ⟨n,?_⟩
      change populationSup Y w ≤ ((x+n : Time) : Mass)
      rw [← ENNReal.coe_toNNReal hf,ENNReal.coe_le_coe]
      exact hn.trans (le_add_of_nonneg_left zero_le)
  rw [← hS]
  exact tendsto_measure_iUnion_atTop hm

