-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_reverse_population_classifies_both_terminal_marks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:21:48.113344+00:00
-- url     : https://prove2.me/submissions/21997e66-f1c9-4b30-a395-b6a46a8c8452

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.LeftRightNhds
import Theorems.hex_60.hex_7e.Thm_Kyprianou_Ch10_LampertiRepair_first_actual_population_endpoint_has_contact
import Theorems.hex_78.hex_0c.Thm_Kyprianou_Ch10_LampertiRepair_actual_occupation_clock_right_continuous_before_positive_band_end
import Theorems.hex_12.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_reverse_population_freezes_at_finite_physical_endpoint
import Theorems.hex_f3.hex_e0.Thm_Kyprianou_Ch10_LampertiRepair_reverse_population_freezes_after_finite_progeny_without_physical_contact
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
theorem solution {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hMeas : Measurable (fun t : Time => Y t w))
    (hRC : ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (hAbs : ∀ s t : Time, s ≤ t → (Y s w = 0 ∨ Y s w = ⊤) → Y t w = Y s w)
    (hBand : ∀ b : Time,
      (∀ s ≤ b, Y s w ≠ 0 ∧ Y s w ≠ ⊤) →
        ∃ d D : Time, 0 < d ∧ d ≤ D ∧ ∀ s ≤ b, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass)) :
    let A := Clock.occupation Y w
    let e := sInf {t : Mass | t ≠ ⊤ ∧ (Y t.toNNReal w = 0 ∨ Y t.toNNReal w = ⊤)}
    let L := if e = ⊤ then Progeny.total Y w else A e.toNNReal
    let kill := e ≠ ⊤ ∧ Y e.toNNReal w = ⊤
    let U (s : Time) := let θ := Clock.inverse A (s : Mass)
      if θ = ⊤ then 0 else Y θ.toNNReal w
    (∀ s : Time, (s : Mass) < L → U s ≠ 0 ∧ U s ≠ ⊤) ∧
    (∀ s : Time, L ≤ (s : Mass) → U s = if kill then ⊤ else 0) ∧
    (∀ s : Time, U s = 0 ↔ ¬ kill ∧ L ≤ (s : Mass)) := by
  let A := Clock.occupation Y w
  let e := sInf {t : Mass | t ≠ ⊤ ∧ (Y t.toNNReal w = 0 ∨ Y t.toNNReal w = ⊤)}
  let L := if e = ⊤ then Progeny.total Y w else A e.toNNReal
  let kill := e ≠ ⊤ ∧ Y e.toNNReal w = ⊤
  let U (s : Time) := let θ := Clock.inverse A (s : Mass)
    if θ = ⊤ then 0 else Y θ.toNNReal w
  obtain ⟨prior,contact⟩ :=
    Kyprianou.Ch10.LampertiRepair.first_actual_population_endpoint_has_contact (fun t => Y t w) hRC
  have H :
      (∀ s : Time, (s : Mass) < L → U s ≠ 0 ∧ U s ≠ ⊤) ∧
      (∀ s : Time, L ≤ (s : Mass) → U s = if kill then ⊤ else 0) := by
    by_cases h : e = ⊤
    · have hP (s : Time) : Y s w ≠ 0 ∧ Y s w ≠ ⊤ := by
        have hse : (s : Mass) < e := by rw [h]; exact ENNReal.coe_lt_top
        obtain ⟨hl,hu⟩ := prior s hse
        exact ⟨hl.ne',hu.ne⟩
      have HH := Kyprianou.Ch10.LampertiRepair.reverse_population_freezes_after_finite_progeny_without_physical_contact Y w hMeas hP
      have hL : L = Progeny.total Y w := if_pos h
      have hk : ¬ kill := fun H => H.1 h
      constructor
      · intro s hs
        exact HH.1 s (hL ▸ hs)
      · intro s hs
        change U s = if kill then ⊤ else 0
        rw [if_neg hk]
        exact HH.2 s (hL ▸ hs)
    · let b := e.toNNReal
      have hb : (b : Mass) = e := ENNReal.coe_toNNReal h
      have hP (s : Time) (hs : s < b) : Y s w ≠ 0 ∧ Y s w ≠ ⊤ := by
        have hse : (s : Mass) < e := by rw [← hb]; exact ENNReal.coe_lt_coe.mpr hs
        obtain ⟨hl,hu⟩ := prior s hse
        exact ⟨hl.ne',hu.ne⟩
      have hEnd : Y b w = 0 ∨ Y b w = ⊤ := contact b hb.symm
      have hC (s : Time) (hs : s < b) : ContinuousWithinAt A (Ici s) s := by
        obtain ⟨t,hst,htb⟩ := exists_between hs
        obtain ⟨d,D,hd,hdD,hBounds⟩ := hBand t (fun r hr => hP r (hr.trans_lt htb))
        exact Kyprianou.Ch10.LampertiRepair.actual_occupation_clock_right_continuous_before_positive_band_end
          Y w t hMeas d D hd hdD hBounds s hst
      have hAb (t : Time) (ht : b ≤ t) := hAbs b t ht hEnd
      have HH := Kyprianou.Ch10.LampertiRepair.reverse_population_freezes_at_finite_physical_endpoint Y w b hP hC hEnd hAb
      refine ⟨?_,?_⟩
      · simpa only [L,h,if_false] using HH.1
      · intro s hs
        have hSame := HH.2 s (by simpa only [L,h,if_false] using hs)
        change U s = _
        rw [show U s = Y b w from hSame]
        rcases hEnd with h0 | hi
        · simp [kill,h,b,h0]
        · simp [kill,h,b,hi]
  refine ⟨H.1,H.2,?_⟩
  intro s
  change U s = 0 ↔ ¬kill ∧ L ≤ (s : Mass)
  by_cases hs : L ≤ (s : Mass)
  · rw [H.2 s hs]
    by_cases hk : kill <;> simp [hk,hs]
  · have hh := (H.1 s (lt_of_not_ge hs)).1
    simp [hh,hs]
