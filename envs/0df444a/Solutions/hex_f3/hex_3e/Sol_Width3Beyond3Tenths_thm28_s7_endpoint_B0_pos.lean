-- Prove2me | solution 1 for Width3Beyond3Tenths.thm28_s7_endpoint_B0_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:27:21.687512+00:00
-- url     : https://prove2.me/submissions/f3720691-9151-4463-aba1-dcf67a568cb9

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution
    (S d q : Int) (hS : 0 < S) (hq0 : 0 ≤ q) (hd : 10000 * d ≤ 3045 * S) :
    0 < 2 * S - 5 * d + q := by omega
