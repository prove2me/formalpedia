-- Prove2me | solution 1 for DynApproxIdx.Main.native_paired_parse_pack_count_growth
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T23:59:30.227777+00:00
-- url     : https://prove2.me/submissions/8cb9284e-f914-4041-9f2b-74a8aaac76b6

import Definitions.hex_f4.hex_29.Def_DynApproxIdx_Main_NativePairedParsePackCountGrowth
import Theorems.hex_9e.hex_d9.Thm_DynApproxIdx_Main_native_parse_pack_count_growth

open DynApproxIdx.Main
open DynApproxIdx.Main.NativePairedParsePackCountGrowth
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass

theorem solution : NativePairedParsePackCountGrowth.Spec := by
  intro t oldRows newRows ht hmid
  have hold := native_parse_pack_count_growth t oldRows ht
  have hnew := native_parse_pack_count_growth (pack t oldRows).2 newRows hmid
  omega
