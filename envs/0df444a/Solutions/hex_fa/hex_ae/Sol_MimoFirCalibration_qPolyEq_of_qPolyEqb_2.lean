-- Prove2me | solution 2 for MimoFirCalibration.qPolyEq_of_qPolyEqb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:59:11.192011+00:00
-- url     : https://prove2.me/submissions/f8c4f1e2-bb4a-4212-a62c-10379af23135

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Theorems.hex_c3.hex_5b.Thm_MimoFirCalibration_qEq_refl
import Theorems.hex_e6.hex_2c.Thm_MimoFirCalibration_qPolyCoeffAt_eq_zero_of_ge
import Theorems.hex_5a.hex_a3.Thm_MimoFirCalibration_qPolyEq_of_aux

open MimoFirCalibration

theorem solution {p q : QPoly} (h : qPolyEqb p q = true) : qPolyEq p q := by
  intro k
  unfold qPolyEqb at h
  by_cases hk : k < Nat.max p.length q.length
  · exact qPolyEq_of_aux (Nat.max p.length q.length) h k hk
  · have hge : Nat.max p.length q.length ≤ k := Nat.le_of_not_lt hk
    have hp : p.length ≤ k := Nat.le_trans (Nat.le_max_left p.length q.length) hge
    have hq : q.length ≤ k := Nat.le_trans (Nat.le_max_right p.length q.length) hge
    rw [qPolyCoeffAt_eq_zero_of_ge p k hp, qPolyCoeffAt_eq_zero_of_ge q k hq]
    exact qEq_refl qZero
