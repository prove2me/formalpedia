-- Prove2me | solution 1 for Renneson.Research.Modulus.Small.five_labels_C
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:44:46.420435+00:00
-- url     : https://prove2.me/submissions/bf97f928-2bca-4f3b-8e27-dfc1b516bf45

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson.Research.Modulus.Small
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem five_labels_C_25 : (anchored 25 4).isEmpty = true := by decide +kernel
theorem five_labels_C_26 : (anchored 26 4).isEmpty = true := by decide +kernel
theorem five_labels_C_27 : (anchored 27 4).isEmpty = true := by decide +kernel
theorem five_labels_C : emptyRange 4 25 3 = true := by
  simp only [emptyRange, show List.range' 25 3 = [25, 26, 27] from rfl, List.all_cons, List.all_nil,
    five_labels_C_25, five_labels_C_26, five_labels_C_27, Bool.and_true]
end Renneson.Research.Modulus.Small

theorem solution : type_of% @Renneson.Research.Modulus.Small.five_labels_C := @Renneson.Research.Modulus.Small.five_labels_C
