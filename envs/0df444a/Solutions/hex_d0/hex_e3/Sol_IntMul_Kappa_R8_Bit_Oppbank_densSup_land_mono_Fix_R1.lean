-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.densSup_land_mono_Fix_R1
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T21:54:37.254808+00:00
-- url     : https://prove2.me/submissions/70b6278e-f61b-4323-b8c5-14797ee561d1

import Definitions.hex_e7.hex_c9.Def_IntMul_Kappa_R8_Data_BitOppbankLandMonoFixA5
import Definitions.hex_01.hex_78.Def_IntMul_Kappa_R8_Data_BitOppbankLandMonoFixA6
import Definitions.hex_c0.hex_ed.Def_IntMul_Kappa_R8_Data_BitOppbankLandMonoFixA7
import Definitions.hex_83.hex_e4.Def_IntMul_Kappa_R8_Data_BitOppbankLandMonoFixA8
import Definitions.hex_4a.hex_9b.Def_IntMul_Kappa_R8_Data_BitOppbankLandMonoFixA9
import Definitions.hex_a5.hex_c5.Def_IntMul_Kappa_R8_Data_BitOppbankPndFix
import Definitions.hex_39.hex_52.Def_IntMul_Kappa_R8_Data_BitOppbankSupG
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
open IntMul.Kappa.R8.Bit.Oppbank.Pnd
open IntMul.Kappa.R8.Bit.Oppbank.SupG

theorem solution (n : ℕ) (hn0 : 12500 ≤ n) (hn1 : n < 25000) :
    ((!Nat.blt (dimF (Nat.land (argF n) 65535)) (dimF n) ||
      Nat.beq (Nat.land (densSupG (Nat.land (argF n) 65535)) (densSupG n))
        (densSupG (Nat.land (argF n) 65535))) = true) ∧
    ((!Nat.blt (dimF (Nat.shiftRight (argF n) 16)) (dimF n) ||
      Nat.beq (Nat.land (densSupG (Nat.shiftRight (argF n) 16)) (densSupG n))
        (densSupG (Nat.shiftRight (argF n) 16))) = true) := by
  constructor
  · -- arg0
    by_cases h5 : n < 15000
    ·
      have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA5.land0_range n (by omega) h5
      simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA5.arg0] using h
    ·
      by_cases h6 : n < 17500
      ·
        have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA6.land0_range n (by omega) h6
        simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA6.arg0] using h
      ·
        by_cases h7 : n < 20000
        ·
          have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA7.land0_range n (by omega) h7
          simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA7.arg0] using h
        ·
          by_cases h8 : n < 22500
          ·
            have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA8.land0_range n (by omega) h8
            simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA8.arg0] using h
          ·
            by_cases h9 : n < 25000
            ·
              have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA9.land0_range n (by omega) h9
              simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA9.arg0] using h
            ·
              omega
  · -- arg1
    by_cases h5 : n < 15000
    ·
      have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA5.land1_range n (by omega) h5
      simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA5.arg1] using h
    ·
      by_cases h6 : n < 17500
      ·
        have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA6.land1_range n (by omega) h6
        simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA6.arg1] using h
      ·
        by_cases h7 : n < 20000
        ·
          have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA7.land1_range n (by omega) h7
          simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA7.arg1] using h
        ·
          by_cases h8 : n < 22500
          ·
            have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA8.land1_range n (by omega) h8
            simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA8.arg1] using h
          ·
            by_cases h9 : n < 25000
            ·
              have h := IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA9.land1_range n (by omega) h9
              simpa [IntMul.Kappa.R8.Bit.Oppbank.LandMonoFixA9.arg1] using h
            ·
              omega
