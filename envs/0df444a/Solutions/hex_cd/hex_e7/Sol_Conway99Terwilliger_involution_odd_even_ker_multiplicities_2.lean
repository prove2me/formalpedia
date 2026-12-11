-- Prove2me | solution 2 for Conway99Terwilliger.involution_odd_even_ker_multiplicities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:23:55.604575+00:00
-- url     : https://prove2.me/submissions/f7b030f1-d7cc-492a-9f74-d5389682b898

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW
import Theorems.hex_3f.hex_9c.Thm_Conway99Terwilliger_solve_3a_4b

open Conway99Terwilliger

theorem solution (m3 m4 : Nat)
    (hdim : m3 + m4 = 35)
    (htr : 3 * m3 = 4 * m4) :
    m3 = 20 ∧ m4 = 15 :=
  solve_3a_4b m3 m4 35 0 20 15 hdim htr rfl rfl
