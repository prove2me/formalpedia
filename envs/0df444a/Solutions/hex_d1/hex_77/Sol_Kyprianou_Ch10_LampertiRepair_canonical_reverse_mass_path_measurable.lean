-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.canonical_reverse_mass_path_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:00:19.840488+00:00
-- url     : https://prove2.me/submissions/ba67a828-bb41-43ce-9781-fa20ff4ce983

import Theorems.hex_ee.hex_b1.Thm_Kyprianou_Ch10_LampertiRepair_inverse_strictly_before_cutoff_iff_level_below_occupation
import Theorems.hex_c8.hex_e8.Thm_Kyprianou_Ch10_LampertiRepair_canonical_mass_path_joint_readout
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution :
    ∃ R : (Time → Mass) → Time → ℝ × ℝ, Measurable R ∧
      ∀ p : Time → Mass, (∀ t, ContinuousWithinAt p (Ici t) t) → ∀ t : Time,
        let φ := Clock.inverse (Clock.occupation (fun s (_ : Unit) => p s) ()) (t : Mass)
        R p t = encodeKilled (if φ = ⊤ then none else
          if p φ.toNNReal = ⊤ then none else some (p φ.toNNReal).toReal) := by
  obtain ⟨G,hG,hGood⟩ := Kyprianou.Ch10.LampertiRepair.canonical_mass_path_joint_readout
  let A (p : Time → Mass) := Clock.occupation (fun s z => G (s,z)) p
  let φ (t : Time) (p : Time → Mass) := Clock.inverse (A p) (t : Mass)
  have hA (t : Time) : Measurable (fun p => A p t) := by
    change Measurable (fun p => ∫⁻ s in Icc (0 : ℝ) (t : ℝ),
      G (Real.toNNReal s,p) ∂(volume : Measure ℝ))
    have hj : Measurable (fun z : (Time → Mass) × ℝ => G (Real.toNNReal z.2,z.1)) :=
      hG.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    exact hj.lintegral_prod_right'
  have hLt (t r : Time) : MeasurableSet {p | φ t p < (r : Mass)} := by
    have H : {p | φ t p < (r : Mass)} = {p | (t : Mass) < A p r} := by
      ext p
      exact Kyprianou.Ch10.LampertiRepair.inverse_strictly_before_cutoff_iff_level_below_occupation (fun s (_ : Unit) => G (s,p)) (t : Mass) r
    rw [H]
    exact measurableSet_lt measurable_const (hA r)
  have hφ (t : Time) : Measurable (φ t) := by
    apply measurable_of_Iio
    intro z
    change MeasurableSet {p | φ t p < z}
    by_cases hz : z = ⊤
    · subst z
      have H : {p | φ t p < (⊤ : Mass)} = ⋃ n : ℕ, {p | φ t p < ((n : Time) : Mass)} := by
        ext p
        constructor
        · intro hp
          obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt (show φ t p < ⊤ from hp))
          exact mem_iUnion.mpr ⟨n,by simpa only [mem_setOf_eq,ENNReal.coe_natCast] using hn⟩
        · intro hp
          obtain ⟨n,hn⟩ := mem_iUnion.mp hp
          exact (show φ t p < ((n : Time) : Mass) from hn).trans ENNReal.coe_lt_top
      rw [H]
      exact MeasurableSet.iUnion (fun n => hLt t (n : Time))
    · have H := hLt t z.toNNReal
      rwa [ENNReal.coe_toNNReal hz] at H
  let Z (t : Time) (p : Time → Mass) := G ((φ t p).toNNReal,p)
  have hZ (t : Time) : Measurable (Z t) :=
    hG.comp ((ENNReal.measurable_toNNReal.comp (hφ t)).prodMk measurable_id)
  let R (p : Time → Mass) (t : Time) :=
    if φ t p = ⊤ ∨ Z t p = ⊤ then ((0,1) : ℝ × ℝ) else ((Z t p).toReal,0)
  have hm : Measurable R := by
    apply measurable_pi_lambda
    intro t
    exact Measurable.ite (((hφ t) (measurableSet_singleton (⊤ : Mass))).union
        ((hZ t) (measurableSet_singleton (⊤ : Mass)))) measurable_const
      ((hZ t).ennreal_toReal.prodMk measurable_const)
  refine ⟨R,hm,?_⟩
  intro p hp t
  have H (s : Time) : G (s,p) = p s := hGood p hp s
  have hEq : A p = Clock.occupation (fun s (_ : Unit) => p s) () := by
    funext s
    simp only [A,Clock.occupation,H]
  change R p t = _
  simp only [R,Z,φ,hEq,H]
  split_ifs <;> simp_all [encodeKilled]
