-- Prove2me | solution 1 for Width3Beyond3Tenths.thm21_universal_r_chain_r2_at_03045
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:25:52.647457+00:00
-- url     : https://prove2.me/submissions/ed2b9f1f-c3f7-4c15-9744-fe11bd486ac3

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution :
    let d : Int := 3045; let S : Int := 10000
    5 * d * d + 5 * d * S < 2 * S * S := by decide
