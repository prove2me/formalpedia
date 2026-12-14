-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_row_bit_plane
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T02:56:10.096482+00:00
-- url     : https://prove2.me/submissions/1d2c0d89-466c-4f81-80bf-44b24c417626

import Definitions.hex_d9.hex_97.Def_DynApproxIdx_Main_NativeGoodPreparedRowBitPlane
import Theorems.hex_57.hex_55.Thm_DynApproxIdx_Main_native_good_prepared_row_items
import Theorems.hex_f4.hex_56.Thm_DynApproxIdx_Main_native_good_prepared_parse_bit_plane_v2

open DynApproxIdx.Main
open NativeGoodPreparedRowBitPlane NativeGoodPreparedRowItems NativeGoodPreparedParseBitPlaneV2
open NativeSubstringPassInput NativeReplacementTree
open TemporarySideJournal NativeLazyParseSide DynBrooks

theorem solution : NativeGoodPreparedRowBitPlane.Spec := by
  intro w radix widthBase bitBase leftBase rightBase dst rs side d hw hbase hflags
  have hcoverage : ∀ r ∈ rs,
      ∃ b ∈ (fromRows radix widthBase bitBase leftBase rightBase dst rs).items,
        b.1 = r.2 := by
    intro r hr
    exact native_good_prepared_row_items radix widthBase bitBase leftBase rightBase dst rs r hr
  exact native_good_prepared_parse_bit_plane_v2
    (fromRows radix widthBase bitBase leftBase rightBase dst rs) bitBase rs side d hw
    hbase hcoverage hflags
