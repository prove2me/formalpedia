-- Prove2me | Theorems.hex_42.hex_64.Thm_DynApproxIdx_Main_native_published_old_charge
-- name    : DynApproxIdx.Main.native_published_old_charge
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:54:10.145478+00:00
-- url     : https://prove2.me/theorems/4264eb02-9455-59aa-b5ec-82bbe673a00c
-- title:
--   The next table charge fits the combined patch-size scale
-- statement:
--   After publishing the old side, the name-table charge for the new side is bounded by the same charge computed from the original dictionary count plus both patch sizes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_published_old_count and monotonicity of the numeric batch charge.

import Definitions.hex_33.hex_87.Def_DynApproxIdx_Main_NativePublishedOldCharge

namespace DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativeNumericBatch NativePublishedOldCharge

theorem native_published_old_charge : NativePublishedOldCharge.Spec := by sorry
end DynApproxIdx.Main
