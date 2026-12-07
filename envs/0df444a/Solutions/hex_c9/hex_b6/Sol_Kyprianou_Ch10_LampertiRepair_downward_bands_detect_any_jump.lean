-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.downward_bands_detect_any_jump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:27:28.303029+00:00
-- url     : https://prove2.me/submissions/80fcbfd2-f842-4d29-9c27-ac5547521876

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y) (x : Time)
    (hnull : ∀ a b : Time, b < a →
      Y.law x {w | ∃ t : Time, 0 < t ∧ ∃ d : Time, 0 < d ∧
        (∀ s < t, t < s+d → (a : Mass) ≤ Y.process s w) ∧
        (∀ s ≥ t, s < t+d → Y.process s w ≤ (b : Mass))} = 0) :
    ∀ᵐ w ∂Y.law x, ∀ t : Time, 0 < t → ∀ ℓ : Mass,
      Tendsto (fun s : Time => Y.process s w) (𝓝[<] t) (𝓝 ℓ) →
      ℓ ≤ Y.process t w := by
  let v (q : ℚ) : Time := Real.toNNReal q
  let E (p : ℚ × ℚ) : Set Ω := {w | v p.2 < v p.1 ∧ ∃ t : Time, 0 < t ∧ ∃ d : Time, 0 < d ∧
    (∀ s < t, t < s+d → (v p.1 : Mass) ≤ Y.process s w) ∧
    (∀ s ≥ t, s < t+d → Y.process s w ≤ (v p.2 : Mass))}
  have hE (p : ℚ × ℚ) : Y.law x (E p) = 0 := by
    by_cases h : v p.2 < v p.1
    · simpa only [E,h,true_and] using hnull (v p.1) (v p.2) h
    · simp [E,h]
  have hOutside : ∀ᵐ w ∂Y.law x, ¬w ∈ ⋃ p, E p := by
    rw [ae_iff]
    simp only [not_not]
    change Y.law x (⋃ p, E p) = 0
    exact measure_iUnion_null hE
  filter_upwards [hY x,hOutside] with w hw hnot
  intro t ht ℓ hL
  by_contra! hDown
  obtain ⟨q,_,hqL,hqR⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hDown
  obtain ⟨p,_,hpL,hpR⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hqR
  have hpq : v q < v p := ENNReal.coe_lt_coe.mp hpL
  have hPre : {s : Time | (v p : Mass) < Y.process s w} ∈ 𝓝[<] t :=
    hL (Ioi_mem_nhds hpR)
  have hPost : {s : Time | Y.process s w < (v q : Mass)} ∈ 𝓝[≥] t :=
    hw.1 t (Iio_mem_nhds hqL)
  obtain ⟨r, hr, hR⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp hPre
  obtain ⟨z, hz, hZ⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hPost
  let d := min (t-r) (z-t)
  have hd : 0 < d := lt_min (tsub_pos_of_lt hr) (tsub_pos_of_lt hz)
  apply hnot
  refine mem_iUnion.mpr ⟨(p,q),hpq,t,ht,d,hd,?_,?_⟩
  · intro s hs hsd
    have hrs : r < s := by
      by_contra! h
      have hh := add_le_add h (min_le_left (t-r) (z-t))
      rw [add_tsub_cancel_of_le hr.le] at hh
      exact hsd.not_ge hh
    exact (hR ⟨hrs,hs⟩).le
  · intro s hs hsd
    have hh : t+d ≤ z := by
      have hg' : t+d ≤ t+(z-t) := add_le_add_right (min_le_right (t-r) (z-t)) t
      rwa [add_tsub_cancel_of_le hz.le] at hg'
    exact (hZ ⟨hs,hsd.trans_le hh⟩).le
