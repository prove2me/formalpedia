-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_parse_bit_plane_v2
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T02:32:06.260976+00:00
-- url     : https://prove2.me/submissions/adb3439c-426a-4b3e-8f7b-3fd8368fa1fd

import Definitions.hex_fa.hex_c8.Def_DynApproxIdx_Main_NativeGoodPreparedParseBitPlaneV2

open DynApproxIdx.Main
open NativeGoodPreparedParseBitPlaneV2 NativeSubstringPassInput NativeReplacementTree
open TemporarySideJournal NativeLazyParseSide DynBrooks

theorem solution : NativeGoodPreparedParseBitPlaneV2.Spec := by
  intro w g bitBase rs side d hw hbase hcovered hflags r hr
  obtain ⟨b, hb, hid⟩ := hcovered r hr
  have hmem : d.mem (bitBase+r.2) = NativeLazyParseSide.word (side r.2) := by
    rw [hbase, ← hid]
    exact hflags b hb
  change (TemporarySideJournal.observe d).mem (bitBase+r.2) =
    if side r.2 then 1 else 0
  cases hside : side r.2 with
  | false => simp [TemporarySideJournal.observe, hmem, hside, NativeLazyParseSide.word]
  | true =>
      have hpow : 1 < 2^w := Nat.one_lt_pow (by omega) (by decide)
      simp [TemporarySideJournal.observe, hmem, hside, NativeLazyParseSide.word,
        Nat.mod_eq_of_lt hpow]
