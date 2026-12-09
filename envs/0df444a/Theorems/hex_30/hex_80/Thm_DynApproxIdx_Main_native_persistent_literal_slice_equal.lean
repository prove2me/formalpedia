-- Prove2me | Theorems.hex_30.hex_80.Thm_DynApproxIdx_Main_native_persistent_literal_slice_equal
-- name    : DynApproxIdx.Main.native_persistent_literal_slice_equal
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:39:35.01529+00:00
-- url     : https://prove2.me/theorems/3080a32d-b82d-5aec-8380-53163e15a96c
-- title:
--   Compare literal slices by synchronized native walks through two retained parse directories
-- statement:
--   The linked word-RAM program compares arbitrary bounded slices of two words stored in a common persistent recompression grammar. It walks the two five-word pass directories in lockstep, compares the intrinsic left and right boundary symbols and arities, then checks the terminal tag. It returns one exactly when the literal slices are equal. The instruction bound is a fixed constant times the sum of the two source-tree heights plus one per pass. The program uses a reusable nine-word tree scratch record and fixed workspace registers, preserves both stored parses and all input/output, and consumes no random bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 4–5 and 9: comparing literal fragments without expanding them and the LCE queries on bounded search windows. The persistent indexing layout and native traversal are part of the word-RAM implementation.

import Definitions.hex_e8.hex_fd.Def_DynApproxIdx_Main_NativeLiteralSliceEqual

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeLiteralSliceEqual

theorem native_persistent_literal_slice_equal : NativeLiteralSliceEqual.Natural ∧ NativeLiteralSliceEqual.Physical := by sorry
end DynApproxIdx.Main
