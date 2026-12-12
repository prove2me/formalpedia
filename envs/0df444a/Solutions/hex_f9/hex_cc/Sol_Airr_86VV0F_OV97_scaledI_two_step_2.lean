-- Prove2me | solution 2 for Airr_86VV0F.OV97.scaledI_two_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:44:26.286833+00:00
-- url     : https://prove2.me/submissions/76805e60-76d7-47e2-b25e-b6509564a102

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Int) (m : Nat) :
    scaledI n (m + 2) =
      n ^ (m + 2) - ((m + 2 : Nat) : Int) * n ^ (m + 1) +
      ((m + 2 : Nat) : Int) * ((m + 1 : Nat) : Int) * scaledI n m := by
  change n ^ (m + 2) - ((m + 2 : Nat) : Int) * (n ^ (m + 1) - ((m + 1 : Nat) : Int) * scaledI n m) = _
  rw [Int.mul_sub, Int.mul_assoc]; omega
