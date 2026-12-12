-- Prove2me | solution 1 for Airr_86VV0F.OV97.scaledI_two_step
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:47:34.268021+00:00
-- url     : https://prove2.me/submissions/1800efb6-02a1-4c96-b586-df53aa31d400

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Int) (m : Nat) :
    scaledI n (m + 2) =
      n ^ (m + 2) - ((m + 2 : Nat) : Int) * n ^ (m + 1) +
      ((m + 2 : Nat) : Int) * ((m + 1 : Nat) : Int) * scaledI n m := by
  have regroup (x y z : Int) : x - (y - z) = x - y + z := by omega
  rw [scaledI, scaledI, Int.mul_sub, Int.mul_assoc, regroup]
