-- Prove2me | solution 1 for HigherDimSparseRulers.endpoint_atom_product_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:41:40.172745+00:00
-- url     : https://prove2.me/submissions/7a71c7a0-7cb1-402f-9117-59870cf4e62c

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution
    (p_num p_den : Nat) (hden : 0 < p_den)
    (hbudget : 2 * p_num * 121723 * 1000000 ≤ 2310 * p_den * 100000) :
    p_num * 100000 < 95 * p_den := by
  omega
