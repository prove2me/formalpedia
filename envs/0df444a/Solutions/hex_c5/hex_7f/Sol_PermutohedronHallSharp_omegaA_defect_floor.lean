-- Prove2me | solution 1 for PermutohedronHallSharp.omegaA_defect_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:28:53.379614+00:00
-- url     : https://prove2.me/submissions/91c3eacd-9c3f-47c3-91e4-d04e567f3fe0

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution (s : Nat) (hs : s ≥ 1) :
    omegaA s - 150 * Int.ofNat s ≥ -208 := by
  match s with
  | 0 => omega
  | 1 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | 2 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | 3 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | 4 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | 5 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
  | _ + 6 => simp only [omegaA, Int.ofNat_eq_natCast]; omega
