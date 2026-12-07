-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.population_progeny_exit_rewards_match_two_driver_exits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:51:18.883861+00:00
-- url     : https://prove2.me/submissions/e94bf032-e62d-47cd-9bdd-61768156f70d

import Theorems.hex_22.hex_fc.Thm_Kyprianou_Ch10_SupremumRepair_stopped_progeny_finite_at_finite_strict_upcross
import Theorems.hex_a5.hex_aa.Thm_Kyprianou_Ch10_ProgenyClock_finite_lower_progeny_exit_iff_total_finite_and_no_upper_exit
import Theorems.hex_4f.hex_2c.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_at_extinction_eq_total
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross extinction extendedProgenyLaplace)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a q : Time)
    (u l : Mass)
    (hClock : (if upcross Y a w = ⊤ then ⊤ else stoppedProgenyV3 Y w (upcross Y a w)) =
      (if u < l then u else ⊤))
    (hLife : l = Progeny.total Y.process w)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0)
    (hOrder : upcross Y a w < ⊤ → upcross Y a w < extinction Y w)
    (hTie : l < ⊤ → l ≠ u) :
    (upcross Y a w < extinction Y w ↔ u < l) ∧
    (upcross Y a w < extinction Y w →
      discountedProgenyV3 Y q w (upcross Y a w) = extendedProgenyLaplace q u) ∧
    (w ∈ LowerProgenyExitV3 Y a ↔ l < u) ∧
    (discountedProgenyV3 Y q w (extinction Y w) = extendedProgenyLaplace q l) := by
  let p := upcross Y a w
  have hp : p < extinction Y w ↔ p < ⊤ :=
    ⟨fun h => h.trans_le le_top,hOrder⟩
  have hP (h : p < ⊤) : stoppedProgenyV3 Y w p < ⊤ :=
    Kyprianou.Ch10.SupremumRepair.stopped_progeny_finite_at_finite_strict_upcross Y w a h
  have hEquiv : p < ⊤ ↔ u < l := by
    constructor
    · intro h
      by_contra! hContra
      have hh := hClock
      rw [if_neg h.ne,if_neg (not_lt.mpr hContra)] at hh
      exact (hP h).ne hh
    · intro h
      by_contra! hN
      have hTop : p = ⊤ := top_unique hN
      have hh := hClock
      rw [if_pos hTop,if_pos h] at hh
      exact h.ne_top hh.symm
  have hUpper := hp.trans hEquiv
  refine ⟨hUpper,?_,?_,?_⟩
  · intro h
    have hh := hClock
    rw [if_neg (hp.mp h).ne,if_pos (hUpper.mp h)] at hh
    exact congrArg (extendedProgenyLaplace q) hh
  · rw [Kyprianou.Ch10.ProgenyClock.finite_lower_progeny_exit_iff_total_finite_and_no_upper_exit Y w a hAbs, ← hLife, hUpper, not_lt]
    constructor
    · rintro ⟨hle,hfin⟩
      exact lt_of_le_of_ne hle (hTie hfin)
    · intro h
      exact ⟨h.le,h.trans_le le_top⟩
  · unfold discountedProgenyV3
    rw [Kyprianou.Ch10.ProgenyClock.stopped_progeny_at_extinction_eq_total Y w hAbs,← hLife]

