-- Prove2me | solution 1 for DynApproxIdx.Main.native_concrete_replacement_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:25:03.432618+00:00
-- url     : https://prove2.me/submissions/155aec12-4274-4330-9e58-285e38a1d26e

import Definitions.hex_a0.hex_b9.Def_DynApproxIdx_Main_NativeConcreteReplacementRows

open DynApproxIdx.Main
open NativeConcreteReplacementRows NativeReplacementTree NumericParsePass

theorem solution : NativeConcreteReplacementRows.Spec := by
  intro t xs
  induction xs generalizing t with
  | nil => simp [NativeReplacementTree.namedRows, NumericParsePass.pack]
  | cons x xs ih =>
      simp [NativeReplacementTree.namedRows, NumericParsePass.pack, ih]

