-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_at_actual_positive_finite_state
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:52:03.552389+00:00
-- url     : https://prove2.me/submissions/6430208a-fadb-4e7a-bc08-17ade0e68783

import Theorems.hex_6c.hex_5a.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_clock_has_requested_level_at_positive_inverse
import Theorems.hex_d3.hex_a1.Thm_Kyprianou_Ch10_LampertiRepair_forward_lamperti_restarts_after_finite_clock
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (ζ : Ω → Mass) (w : Ω) (s : Time)
    (hm : Measurable (fun r : Time => X.path r w))
    (hAlive : lampertiForward X ζ w s ∈ Ioo (0 : Mass) ⊤) :
    ∃ a : Time,
      Clock.inverse (Clock.reciprocal X.path w) (s : Mass) = (a : Mass) ∧
      (a : Mass) < ζ w ∧ (a : Mass) < Levy.firstStrictNegative X.path w ∧
      0 < X.path a w ∧ Clock.reciprocal X.path w a = (s : Mass) ∧
      ∀ t : Time,
        let B := Clock.reciprocal (fun r => X.path (a+r)) w
        let C := Clock.inverse B (t : Mass)
        let τ := Levy.firstStrictNegative (fun r => X.path (a+r)) w
        let κ := ζ w - (a : Mass)
        lampertiForward X ζ w (s+t) =
          if κ ≠ ⊤ ∧ κ ≤ C then ⊤
          else if τ ≠ ⊤ ∧ τ ≤ C then 0
          else if C = ⊤ then ⊤
          else ENNReal.ofReal (X.path (a+C.toNNReal) w) := by
  let A := Clock.reciprocal X.path w
  let C := Clock.inverse A (s : Mass)
  let τ := Levy.firstStrictNegative X.path w
  change (if ζ w ≠ ⊤ ∧ ζ w ≤ C then ⊤
    else if τ ≠ ⊤ ∧ τ ≤ C then 0
    else if C = ⊤ then ⊤
    else ENNReal.ofReal (X.path C.toNNReal w)) ∈ Ioo (0 : Mass) ⊤ at hAlive
  by_cases hk : ζ w ≠ ⊤ ∧ ζ w ≤ C
  · simp [hk] at hAlive
  by_cases ht : τ ≠ ⊤ ∧ τ ≤ C
  · simp [hk,ht] at hAlive
  by_cases hC : C = ⊤
  · simp only [if_neg hk, if_neg ht, if_pos hC] at hAlive
    exact (lt_irrefl _ hAlive.2).elim
  let a := C.toNNReal
  have ha : (a : Mass) = C := ENNReal.coe_toNNReal hC
  have haζ : (a : Mass) < ζ w := by
    rw [ha]
    by_contra! h
    exact hk ⟨ne_top_of_le_ne_top hC h,h⟩
  have haτ : (a : Mass) < τ := by
    rw [ha]
    by_contra! h
    exact ht ⟨ne_top_of_le_ne_top hC h,h⟩
  have hPos : 0 < X.path a w := by
    simpa only [hk,ht,hC,if_false,mem_Ioo,ENNReal.ofReal_pos,ENNReal.ofReal_lt_top,and_true] using hAlive
  have hLev := Kyprianou.Ch10.LampertiRepair.reciprocal_clock_has_requested_level_at_positive_inverse
    (fun r => X.path r w) s a hm (hX.1 w a) hPos ha.symm
  have hBefore (r : Time) (hr : r < a) : 0 ≤ X.path r w := by
    by_contra! hn
    have H : τ ≤ (r : Mass) := sInf_le ⟨ENNReal.coe_ne_top,by simpa using hn⟩
    exact haτ.not_ge (H.trans (ENNReal.coe_le_coe.mpr hr.le))
  exact ⟨a,ha.symm,haζ,haτ,hPos,hLev,fun t =>
    Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_after_finite_clock X ζ w a s t hBefore haζ hLev⟩
