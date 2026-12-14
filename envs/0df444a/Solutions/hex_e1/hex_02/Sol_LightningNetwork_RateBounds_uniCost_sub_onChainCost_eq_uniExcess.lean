-- Prove2me | solution 1 for LightningNetwork.RateBounds.uniCost_sub_onChainCost_eq_uniExcess
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:07.017377+00:00
-- url     : https://prove2.me/submissions/3164cbb0-4bca-47c8-a30b-a56804a343dc

import Mathlib
import Definitions.hex_1a.hex_0b.Def_LightningNetwork_RateBounds_uniCost
import Definitions.hex_72.hex_78.Def_LightningNetwork_RateBounds_onChainCost
import Definitions.hex_e3.hex_f6.Def_LightningNetwork_RateBounds_uniExcess

open LightningNetwork.RateBounds

theorem solution (lam r B C m : ℝ) (hlam : 0 < lam) (hr : 0 < r)
    (hm : 0 < m) :
    uniCost B r lam m - onChainCost C r lam = uniExcess (Real.log (1 + r / lam)) B C m := by
  have hbase : (r + lam) / lam = 1 + r / lam := by
    rw [add_div, div_self hlam.ne', add_comm]
  have hpos : 0 < 1 + r / lam := by positivity
  unfold uniCost onChainCost uniExcess
  rw [hbase, Real.rpow_def_of_pos hpos, Real.exp_log hpos, sub_add_eq_sub_sub,
    sub_self, zero_sub, div_neg, div_div_eq_mul_div, div_eq_mul_inv B]
  ring
