-- Prove2me | solution 1 for Airr_86VV0F.OV97.obstruction_m1_m2_cert
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:29:13.047812+00:00
-- url     : https://prove2.me/submissions/dc103a66-b567-4cfc-a74f-1d72abce2088

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution :
    -((4 : Int) * (fact 4 : Int)) = -96 ∧
    -((8 : Int) * (fact 8 : Int)) = -322560 := by
  decide
