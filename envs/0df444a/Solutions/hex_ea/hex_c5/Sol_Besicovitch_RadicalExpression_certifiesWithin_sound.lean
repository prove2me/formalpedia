-- Prove2me | solution 1 for Besicovitch.RadicalExpression.certifiesWithin_sound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:01.956783+00:00
-- url     : https://prove2.me/submissions/c2c0b3b5-b6cd-4548-8919-66529a1f5d64

module
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Mathlib.Analysis.Real.Sqrt
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Theorems.hex_fc.hex_07.Thm_Besicovitch_RadicalExpression_enclosure_sound
public import Theorems.hex_6a.hex_93.Thm_Besicovitch_RationalExpression_enclosure_sound


set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RadicalExpression
namespace Besicovitch.RadicalExpression
theorem _root_.solution {n : ℕ} {f : RadicalExpression n}
    {X : Fin n → RationalInterval} {x : Fin n → ℝ} (hx : ∀ i, (X i).Contains (x i))
    {target : RationalInterval} (h : f.certifiesWithin X target = true) :
    target.Contains (f.eval x) := by
  unfold certifiesWithin at h
  cases hI : f.enclosure X with
  | none => simp [hI] at h
  | some I =>
      rw [hI] at h
      have hsub := of_decide_eq_true h
      have hvalue := enclosure_sound hx hI
      constructor
      · have hlower : (target.lower : ℝ) ≤ I.lower := by exact_mod_cast hsub.1
        exact hlower.trans hvalue.1
      · have hupper : (I.upper : ℝ) ≤ target.upper := by exact_mod_cast hsub.2
        exact hvalue.2.trans hupper
end Besicovitch.RadicalExpression
