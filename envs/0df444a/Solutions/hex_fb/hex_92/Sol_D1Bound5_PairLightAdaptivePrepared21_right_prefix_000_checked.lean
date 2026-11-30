-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared21.right_prefix_000_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T03:33:30.012712+00:00
-- url     : https://prove2.me/submissions/006301aa-08a3-4fd5-be43-b16cda04db02

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8b.hex_e6.Def_D1Bound5_SmallPairLightAdaptiveData21_Definitions
import Definitions.hex_3d.hex_c3.Def_D1Bound5_SmallPairLightData21RightCached_Definitions
import Definitions.hex_89.hex_07.Def_D1Bound5_SmallPairLightData21RightRows_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions
import Theorems.hex_da.hex_2c.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_000_part00_checked
import Theorems.hex_49.hex_11.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_000_part01_checked
import Theorems.hex_ae.hex_cb.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_000_part02_checked
import Theorems.hex_0f.hex_7e.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_000_part03_checked
import Theorems.hex_ac.hex_c0.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_000_part04_checked
import Theorems.hex_57.hex_5d.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_000_part05_checked
import Theorems.hex_91.hex_0a.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_000_part06_checked
import Theorems.hex_88.hex_71.Thm_D1Bound5_pairLightSelectedFloorPrefixBool_of_add

section
namespace D1Bound5.PairLightAdaptivePrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 82
      rightCached000 rightRows000 = true := by
  have h0072 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 10
      (PairLightPrepared21.rightCached.drop 72) (PairLightPrepared21.rightRows.drop 72) = true := right_parallel_000_part06_checked
  have h0060 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 22
      (PairLightPrepared21.rightCached.drop 60) (PairLightPrepared21.rightRows.drop 60) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared21.sieve 12 10
      (PairLightPrepared21.rightCached.drop 60) (PairLightPrepared21.rightRows.drop 60)
    · exact right_parallel_000_part05_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0072
  have h0048 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 34
      (PairLightPrepared21.rightCached.drop 48) (PairLightPrepared21.rightRows.drop 48) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared21.sieve 12 22
      (PairLightPrepared21.rightCached.drop 48) (PairLightPrepared21.rightRows.drop 48)
    · exact right_parallel_000_part04_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0060
  have h0036 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 46
      (PairLightPrepared21.rightCached.drop 36) (PairLightPrepared21.rightRows.drop 36) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared21.sieve 12 34
      (PairLightPrepared21.rightCached.drop 36) (PairLightPrepared21.rightRows.drop 36)
    · exact right_parallel_000_part03_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0048
  have h0024 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 58
      (PairLightPrepared21.rightCached.drop 24) (PairLightPrepared21.rightRows.drop 24) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared21.sieve 12 46
      (PairLightPrepared21.rightCached.drop 24) (PairLightPrepared21.rightRows.drop 24)
    · exact right_parallel_000_part02_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0036
  have h0012 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 70
      (PairLightPrepared21.rightCached.drop 12) (PairLightPrepared21.rightRows.drop 12) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared21.sieve 12 58
      (PairLightPrepared21.rightCached.drop 12) (PairLightPrepared21.rightRows.drop 12)
    · exact right_parallel_000_part01_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0024
  have h0000 : pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 82
      (PairLightPrepared21.rightCached.drop 0) (PairLightPrepared21.rightRows.drop 0) = true := by
    apply pairLightSelectedFloorPrefixBool_of_add 1 1 PairLightPrepared21.sieve 12 70
      (PairLightPrepared21.rightCached.drop 0) (PairLightPrepared21.rightRows.drop 0)
    · exact right_parallel_000_part00_checked
    · simpa only [List.drop_drop, Nat.reduceAdd] using h0012
  exact h0000

end D1Bound5.PairLightAdaptivePrepared21
end
