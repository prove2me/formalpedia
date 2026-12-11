-- Prove2me | solution 1 for MimoFirCalibration.qPolyCoeffAt_eq_zero_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:58:25.008712+00:00
-- url     : https://prove2.me/submissions/a5c70820-b18b-46e7-8a30-651e23b49511

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution : ∀ (p : QPoly) (k : Nat), p.length ≤ k →
    qPolyCoeffAt p k = qZero := by
  intro p
  induction p with
  | nil => intro k _; cases k <;> rfl
  | cons c cs ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ n => exact ih n (by simpa using hk)
