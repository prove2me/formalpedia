-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T11:16:23.188866+00:00
-- url     : https://prove2.me/submissions/0682254d-902c-46cf-8d65-f28815759174

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution : ∀ n : Nat, sum1 (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by simp [sum1, solution n]
