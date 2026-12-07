-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_negative_clock_on_observed_paths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:21:10.956971+00:00
-- url     : https://prove2.me/submissions/ff367d66-5d0c-4e58-85b6-47c943e11ef7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_14.hex_13.Thm_Kyprianou_Ch10_LampertiRepair_rational_bad_mark_cut_observer
import Theorems.hex_e3.hex_2c.Thm_Kyprianou_Ch10_LampertiRepair_strict_bad_mark_equals_genuine_lifetime

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution :
    ∃ c : (Time → ℝ) → Mass, Measurable c ∧
      ∀ p : Time → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        c p = Levy.firstStrictNegative (fun t (_ : Unit) => p t) () := by
  let V (p : Time → ℝ) (t : Time) := (p t,(0 : ℝ))
  let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
  let R (p : Time → ℝ × ℝ) : Mass :=
    ⨅ q : ℚ, if p (Real.toNNReal (q : ℝ)) ∈ bad then
      (Real.toNNReal (q : ℝ) : Mass) else ⊤
  have Obs := Kyprianou.Ch10.LampertiRepair.rational_bad_mark_cut_observer
  have hm : Measurable V := measurable_pi_lambda _ fun t =>
    (measurable_pi_apply t).prodMk measurable_const
  refine ⟨R ∘ V,Obs.1.comp hm,?_⟩
  intro p hp
  let X := fun t (_ : Unit) => p t
  let ki := fun _ : Unit => (⊤ : Mass)
  have he : (fun t => encodeKilled (Killing.atLifetime X ki t ())) = V p := by
    funext t
    simp [V,X,ki,Killing.atLifetime,encodeKilled]
  have H := Kyprianou.Ch10.LampertiRepair.strict_bad_mark_equals_genuine_lifetime X ki () hp
  dsimp only at H
  simp_rw [fun t => congrFun he t] at H
  have hh := (Obs.2.1 (V p) H.2).trans H.1
  change R (V p) = _
  rw [show R (V p) = Killing.firstLifetime (Levy.firstStrictNegative X) ki () from hh]
  simp [Killing.firstLifetime,ki,X]
