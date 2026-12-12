-- Prove2me | solution 1 for Immanant2QuotientRG.nonneg_of_isNonnegInt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:11:32.878173+00:00
-- url     : https://prove2.me/submissions/0e7cdebe-72a7-4906-989d-58afd83c8bc4

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (c : Int) (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => cases h
