-- Prove2me | solution 1 for Conway99Terwilliger.profile_D_saturates_dim14_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:20:57.759953+00:00
-- url     : https://prove2.me/submissions/1b41741a-ac2a-48c9-ad2c-52fd1c100383

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    -- For Profile D (c1=1, c2=0, c3=0, c4=0, c5=1/4), 4*(2*c1 + c2 - 4*c3 - 4*c4 + 4*c5) = 12 = 4*3
    (2 * 4 * 1 + 4 * 0 - 4 * 0 - 4 * 0 + 4 * 1 : Int) = 4 * 3 := by decide
