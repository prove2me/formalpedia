-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_after_finite_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:15:11.136636+00:00
-- url     : https://prove2.me/submissions/6280cc46-2561-43a7-a13c-0eb9e9015007

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_0f.hex_ff.Thm_Kyprianou_Ch10_Bridges_strict_negative_entry_decomposes_after_clean_past
import Theorems.hex_52.hex_69.Thm_Kyprianou_Ch10_LampertiRepair_shifted_clock_inverse
import Theorems.hex_09.hex_4a.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_clock_shifts
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (ζ : Ω → Mass) (w : Ω) (a s t : Time)
    (hPre : ∀ r < a, 0 ≤ X.path r w)
    (hζ : (a : Mass) < ζ w)
    (hLevel : Clock.reciprocal X.path w a = (s : Mass)) :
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
  let B := Clock.reciprocal (fun r => X.path (a+r)) w
  let C := Clock.inverse B (t : Mass)
  let τ := Levy.firstStrictNegative (fun r => X.path (a+r)) w
  let κ := ζ w - (a : Mass)
  have hA : Monotone A := fun _ _ hle => lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast hle))
  have hAdd (r : Time) : A (a+r) = (s : Mass)+B r := by
    rw [← hLevel]
    exact Kyprianou.Ch10.LampertiRepair.reciprocal_clock_shifts (fun t => X.path t w) a r
  have hClock : Clock.inverse A (↑(s+t)) = (a : Mass)+C := Kyprianou.Ch10.LampertiRepair.shifted_clock_inverse A B a s t hA hLevel hAdd
  have hPass : Levy.firstStrictNegative X.path w = (a : Mass)+τ :=
    Kyprianou.Ch10.Bridges.strict_negative_entry_decomposes_after_clean_past X.path w a hPre
  have hKill : ζ w = (a : Mass)+κ := by
    dsimp [κ]
    rw [add_comm,tsub_add_cancel_of_le hζ.le]
  have hfin (b : Mass) : (a : Mass)+b ≠ ⊤ ↔ b ≠ ⊤ := by simp
  have hle (b c : Mass) : (a : Mass)+b ≤ (a : Mass)+c ↔ b ≤ c := by
    constructor
    · intro h
      by_contra! hh
      exact (ENNReal.add_lt_add_left ENNReal.coe_ne_top hh).not_ge h
    · intro h
      exact add_le_add_right h _
  change lampertiForward X ζ w (s+t) =
      if κ ≠ ⊤ ∧ κ ≤ C then ⊤
      else if τ ≠ ⊤ ∧ τ ≤ C then 0
      else if C = ⊤ then ⊤
      else ENNReal.ofReal (X.path (a+C.toNNReal) w)
  unfold lampertiForward
  change (if ζ w ≠ ⊤ ∧ ζ w ≤ Clock.inverse A (↑(s+t)) then ⊤
    else if Levy.firstStrictNegative X.path w ≠ ⊤ ∧
        Levy.firstStrictNegative X.path w ≤ Clock.inverse A (↑(s+t)) then 0
    else if Clock.inverse A (↑(s+t)) = ⊤ then ⊤
    else ENNReal.ofReal (X.path (Clock.inverse A (↑(s+t))).toNNReal w)) = _
  simp only [hClock,hPass,hKill,hfin,hle]
  by_cases hC : C = ⊤
  · simp [hC]
  · have hNext := ENNReal.toNNReal_add (r₁ := (a : Mass)) ENNReal.coe_ne_top hC
    simp [hC,hNext]
