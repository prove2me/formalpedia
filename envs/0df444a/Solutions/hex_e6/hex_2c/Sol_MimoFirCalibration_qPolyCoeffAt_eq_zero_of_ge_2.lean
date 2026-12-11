-- Prove2me | solution 2 for MimoFirCalibration.qPolyCoeffAt_eq_zero_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:58:43.035348+00:00
-- url     : https://prove2.me/submissions/6713644c-495c-44d3-8eb9-0e79c4f320b5

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution : ∀ (p : QPoly) (k : Nat), p.length ≤ k →
    qPolyCoeffAt p k = qZero
  | [], _, _ => rfl
  | _ :: cs, 0, h => by simp at h
  | _ :: cs, k + 1, h => by
      simp only [List.length_cons] at h
      exact solution cs k (by omega)
