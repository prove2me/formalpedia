-- Prove2me | solution 1 for Kyprianou.Ch02.bvLevyPositiveJumpSumSeriesSummableV1
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:07.97047+00:00
-- url     : https://prove2.me/submissions/168e7b00-5d17-43b8-ac69-8d2b93ba317e

import Mathlib.Data.NNReal.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Lean.Elab.Tactic.Omega

open Filter Set Topology
open scoped NNReal
set_option autoImplicit false

private noncomputable def point (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

private theorem point_pos (n : ℕ) : 0 < point n := by
  exact inv_pos.mpr (add_pos_of_nonneg_of_pos zero_le zero_lt_one)

private theorem point_le_one (n : ℕ) : point n ≤ 1 := by
  apply (inv_le_one₀ (add_pos_of_nonneg_of_pos (zero_le : 0 ≤ (n : ℝ≥0)) zero_lt_one)).mpr
  exact le_add_of_nonneg_left zero_le

private theorem point_anti : StrictAnti point := by
  intro m n hmn
  exact inv_strictAnti₀
    (add_pos_of_nonneg_of_pos (zero_le : 0 ≤ (m : ℝ≥0)) zero_lt_one)
    (by simpa [add_comm] using
      (add_lt_add_right (Nat.cast_lt.mpr hmn : (m : ℝ≥0) < (n : ℝ≥0)) (1 : ℝ≥0)))

private noncomputable def spike (s : ℝ≥0) : ℝ := by
  classical
  exact if s ∈ range point then 1 else 0

private theorem spike_lim_zero (n : ℕ) :
    limUnder (nhdsWithin (point n) (Iio (point n))) spike = 0 := by
  classical
  haveI : (nhdsWithin (point n) (Iio (point n))).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, point_pos n⟩
  have hzero : spike =ᶠ[nhdsWithin (point n) (Iio (point n))] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhdsLT (point_anti (Nat.lt_succ_self n))] with s hs
    have hnot : s ∉ range point := by
      rintro ⟨m, rfl⟩
      by_cases hmn : m ≤ n
      · exact (not_lt_of_ge (point_anti.antitone hmn)) hs.2
      · have hnm : n + 1 ≤ m := by omega
        exact (not_lt_of_ge (point_anti.antitone hnm)) hs.1
    simp only [spike, if_neg hnot]
  exact (tendsto_const_nhds.congr' hzero.symm).limUnder_eq

theorem solution :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω]
      (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0),
      Summable fun s : Ioc (0 : ℝ≥0) t =>
        max (X s.1 ω - limUnder (nhdsWithin s.1 (Iio s.1)) (fun u => X u ω)) 0) := by
  classical
  intro h
  letI : MeasurableSpace Unit := ⊤
  have hsum := h (fun s (_ : Unit) => spike s) () (1 : ℝ≥0)
  let e : ℕ → Ioc (0 : ℝ≥0) 1 := fun n => ⟨point n, point_pos n, point_le_one n⟩
  have he : Function.Injective e := by
    intro m n hmn
    exact point_anti.injective (congrArg Subtype.val hmn)
  have hs := hsum.comp_injective he
  have hone : Summable (fun _ : ℕ => (1 : ℝ)) := hs.congr fun n => by
    change max (spike (point n) - limUnder (nhdsWithin (point n) (Iio (point n))) spike) 0 = 1
    rw [spike_lim_zero]
    simp [spike]
  have hc : (1 : ℝ) = 0 := (summable_const_iff (1 : ℝ)).mp hone
  exact one_ne_zero hc

#print axioms solution
