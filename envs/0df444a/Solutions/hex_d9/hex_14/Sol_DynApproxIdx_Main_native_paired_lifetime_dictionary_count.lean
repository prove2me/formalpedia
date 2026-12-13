-- Prove2me | solution 1 for DynApproxIdx.Main.native_paired_lifetime_dictionary_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T00:14:48.844072+00:00
-- url     : https://prove2.me/submissions/85a9e3b5-c90f-401f-b764-a2777a4374ab

import Definitions.hex_b3.hex_de.Def_DynApproxIdx_Main_NativePairedLifetimeDictionaryCount
import Theorems.hex_ee.hex_d9.Thm_DynApproxIdx_Main_native_paired_parse_pack_count_growth

open DynApproxIdx.Main
open DynApproxIdx.Main.NativePairedLifetimeDictionaryCount
open DynApproxIdx.Main.NativePairedParsePackCountGrowth
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NumericParsePass

theorem solution : NativePairedLifetimeDictionaryCount.Spec := by
  intro n
  induction n with
  | zero =>
      intro t oldRows newRows _ _ _ _
      simp
  | succ n ih =>
      intro t oldRows newRows hvalid hmid hstep hrows
      have hprev := ih t oldRows newRows
        (by intro i hi; exact hvalid i (by omega))
        (by intro i hi; exact hmid i (by omega))
        (by intro i hi; exact hstep i (by omega))
        (by intro i hi; exact hrows i (by omega))
      have hpair := native_paired_parse_pack_count_growth (t n) (oldRows n) (newRows n)
        (hvalid n (by omega)) (hmid n (by omega))
      rw [hstep n (by omega)]
      have hrow := hrows n (by omega)
      change count (pack (pack (t n) (oldRows n)).2 (newRows n)).2 ≤ count (t 0) + 2*(n+1)
      omega
