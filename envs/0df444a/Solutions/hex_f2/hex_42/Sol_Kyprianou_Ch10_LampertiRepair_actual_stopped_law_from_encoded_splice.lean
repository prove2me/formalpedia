-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_stopped_law_from_encoded_splice
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:43:50.287486+00:00
-- url     : https://prove2.me/submissions/38d8734d-7cd6-4bb7-a3f6-0ab13f32993c

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Theorems.hex_14.hex_13.Thm_Kyprianou_Ch10_LampertiRepair_rational_bad_mark_cut_observer
import Theorems.hex_e3.hex_2c.Thm_Kyprianou_Ch10_LampertiRepair_strict_bad_mark_equals_genuine_lifetime
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ)
    (V : Ω → Time → ℝ × ℝ) (hV : Measurable V) (Y : Ω → Time → ℝ × ℝ)
    (X : Time → ξ → ℝ) (ζ : ξ → Mass)
    (hX : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hG : Measurable (fun w : ξ => fun t : Time => encodeKilled (Killing.atLifetime X ζ t w)))
    (hLaw : P.map V = Q.map (fun w t => encodeKilled (Killing.atLifetime X ζ t w)))
    (hY : ∀ᵐ w ∂P,
      let L := sInf {t : Mass | t ≠ ⊤ ∧ ((V w t.toNNReal).2 ≠ 0 ∨ (V w t.toNNReal).1 < 0)}
      (∀ (t : Time) (a : Mass), ((V w t).2 ≠ 0 ∨ (V w t).1 < 0) → (t : Mass) < a →
        ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
          ((V w (Real.toNNReal (q : ℝ))).2 ≠ 0 ∨ (V w (Real.toNNReal (q : ℝ))).1 < 0)) ∧
      (∀ t : Time, Y w t = if (t : Mass) < L then V w t else (0,1))) :
    P.map Y = Q.map (fun w t => encodeKilled
      (Killing.atLifetime X (Killing.firstLifetime (Levy.firstStrictNegative X) ζ) t w)) := by
  let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
  let read (p : Time → ℝ × ℝ) : Mass :=
    ⨅ q : ℚ, if p (Real.toNNReal (q : ℝ)) ∈ bad then
      (Real.toNNReal (q : ℝ) : Mass) else ⊤
  let F (p : Time → ℝ × ℝ) (t : Time) : ℝ × ℝ := if (t : Mass) < read p then p t else (0,1)
  have Obs := Kyprianou.Ch10.LampertiRepair.rational_bad_mark_cut_observer
  have hF : Measurable F := measurable_pi_lambda _ Obs.2.2
  have H := congrArg (Measure.map F) hLaw
  rw [Measure.map_map hF hV, Measure.map_map hF hG] at H
  refine (Measure.map_congr ?_).trans (H.trans (Measure.map_congr ?_))
  · filter_upwards [hY] with w hw
    have e : read (V w) = sInf {t : Mass | t ≠ ⊤ ∧ V w t.toNNReal ∈ bad} := Obs.2.1 (V w) hw.1
    funext t
    change Y w t = if (t : Mass) < read (V w) then V w t else (0,1)
    rw [e]
    exact hw.2 t
  · apply Eventually.of_forall
    intro w
    let p : Time → ℝ × ℝ := fun t => encodeKilled (Killing.atLifetime X ζ t w)
    have h := Kyprianou.Ch10.LampertiRepair.strict_bad_mark_equals_genuine_lifetime X ζ w (hX w)
    have e : read p = Killing.firstLifetime (Levy.firstStrictNegative X) ζ w :=
      (Obs.2.1 p h.2).trans h.1
    funext t
    change (if (t : Mass) < read p then p t else (0,1)) = _
    rw [e]
    by_cases ht : (t : Mass) < Killing.firstLifetime (Levy.firstStrictNegative X) ζ w
    · have hζ : (t : Mass) < ζ w := ht.trans_le (min_le_right _ _)
      simp [p,ht,hζ,Killing.atLifetime,encodeKilled]
    · simp [ht,Killing.atLifetime,encodeKilled]
