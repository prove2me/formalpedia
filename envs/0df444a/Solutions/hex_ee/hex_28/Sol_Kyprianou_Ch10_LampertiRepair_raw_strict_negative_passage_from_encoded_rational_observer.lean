-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.raw_strict_negative_passage_from_encoded_rational_observer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:35:43.695675+00:00
-- url     : https://prove2.me/submissions/a4966785-cc4d-4704-962d-bb78cae37cee

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Theorems.hex_14.hex_13.Thm_Kyprianou_Ch10_LampertiRepair_rational_bad_mark_cut_observer
import Theorems.hex_e3.hex_2c.Thm_Kyprianou_Ch10_LampertiRepair_strict_bad_mark_equals_genuine_lifetime

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Time → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    Measurable (Levy.firstStrictNegative X) := by
  let V (w : Ω) (t : Time) := encodeKilled (Killing.atLifetime X (fun _ => (⊤ : Mass)) t w)
  let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
  let R (p : Time → ℝ × ℝ) : Mass :=
    ⨅ q : ℚ, if p (Real.toNNReal (q : ℝ)) ∈ bad then
      (Real.toNNReal (q : ℝ) : Mass) else ⊤
  have Obs := Kyprianou.Ch10.LampertiRepair.rational_bad_mark_cut_observer
  have hV : Measurable V := by
    apply measurable_pi_lambda
    intro t
    have e : (fun w => V w t) = fun w => (X t w,0) := by
      funext w
      simp [V,Killing.atLifetime,encodeKilled]
    rw [e]
    exact (hX t).prodMk measurable_const
  have e : R ∘ V = Levy.firstStrictNegative X := by
    funext w
    have H := Kyprianou.Ch10.LampertiRepair.strict_bad_mark_equals_genuine_lifetime X (fun _ => (⊤ : Mass)) w (hR w)
    have h := (Obs.2.1 (V w) H.2).trans H.1
    have H' : R (V w) = Killing.firstLifetime (Levy.firstStrictNegative X) (fun _ => (⊤ : Mass)) w := h
    change R (V w) = _
    rw [H']
    simp [Killing.firstLifetime]
  rw [← e]
  exact Obs.1.comp hV
