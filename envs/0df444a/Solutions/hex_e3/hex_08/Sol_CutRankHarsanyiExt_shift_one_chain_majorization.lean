-- Prove2me | solution 1 for CutRankHarsanyiExt.shift_one_chain_majorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:59:56.170453+00:00
-- url     : https://prove2.me/submissions/9f2b48f7-1c97-4545-acf7-529d4714b22a

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS
import Theorems.hex_1a.hex_2a.Thm_CutRankHarsanyiExt_chain_implies_dom
import Theorems.hex_6d.hex_14.Thm_CutRankHarsanyiExt_chain_suffix_shifted_le
import Theorems.hex_b1.hex_e7.Thm_CutRankHarsanyiExt_dom_takeSum_le

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution (r : Nat) (x y : List Int) (hc : ChainInterlace x y) :
    takeSum r y ≤ takeSum r x ∧
    (sumInt x - sumInt y) + takeSum r y ≤ takeSum (r + 1) x := by
  have hdom := chain_implies_dom x y hc
  have h1 := dom_takeSum_le r x y hdom
  have h2 := chain_suffix_shifted_le r x y hc
  exact ⟨h1, by omega⟩
