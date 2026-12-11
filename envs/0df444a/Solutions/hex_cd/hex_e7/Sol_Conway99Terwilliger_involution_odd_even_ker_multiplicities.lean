-- Prove2me | solution 1 for Conway99Terwilliger.involution_odd_even_ker_multiplicities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:23:25.346219+00:00
-- url     : https://prove2.me/submissions/a72961c3-1bfb-4ccb-a7ea-7a662695bf7b

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW
import Mathlib.Tactic

open Conway99Terwilliger

theorem solution (m3 m4 : Nat)
    (hdim : m3 + m4 = 35)
    (htr : 3 * m3 = 4 * m4) :
    m3 = 20 ∧ m4 = 15 := by omega
