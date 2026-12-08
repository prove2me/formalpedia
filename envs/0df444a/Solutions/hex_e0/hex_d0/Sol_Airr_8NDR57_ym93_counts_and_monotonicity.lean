-- Prove2me | solution 1 for Airr_8NDR57.ym93_counts_and_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:38:35.234887+00:00
-- url     : https://prove2.me/submissions/15d071d4-b31d-45c5-8b80-d74efeb053a0

import Definitions.hex_4c.hex_c0.Def_MagneticPolarizabilityCerts_8NDR57

open Airr_8NDR57

theorem solution :
    (ieq table1.length 10 && ieq table2.length 6 && ieq table3.length 8 &&
     ilt 857143 918918 &&
     ilt 91854 138670 &&
     ilt 200000000000000 209103575871253) = true := rfl
