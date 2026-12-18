-- Prove2me | Theorems.hex_2f.hex_05.Thm_DynApproxIdx_Main_native_fragment_splitter
-- name    : DynApproxIdx.Main.native_fragment_splitter
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:46:07.763786+00:00
-- url     : https://prove2.me/theorems/2f05e1d3-455e-5985-b971-c0f1e6c8f35c
-- title:
--   Bounded native splitter from the endpoint reader and retained interval identity
-- statement:
--   Assume the existing native endpoint reader and the pure statement that the two absolute compressed prefix cuts delimit the retained compressed interior, with the lower cut clamped to the upper cut. The fixed native fragment splitter returns both normalized edge records and the compressed subinterval in at most 192 times one plus the row tree depth, plus 51 steps. The command preserves all protected memory and the two tapes.
-- source:
--   NativeFragmentSplit.program and NativeFragmentEndpoint.NativeEndpointSpec, persistent parse support for Dynamic Approximate Text Indexing.

import Definitions.hex_ec.hex_67.Def_DynApproxIdx_Main_NativeFragmentSplit

open DynApproxIdx.Main DynApproxIdx.Main.NativeFragmentSplit
open DynApproxIdx.Main.NativeFragmentEndpoint (NativeEndpointSpec)

theorem DynApproxIdx.Main.native_fragment_splitter (endpoints : NativeEndpointSpec)
    (alignment : ∀ (op : FragmentPass) (xs : List ParseSymbol) (l r : ℕ), l ≤ r → r ≤ xs.length →
      let x := lookupLeftCut op xs l
      let y := lookupRightCut op xs r
      y ≤ (op.apply xs).length ∧
        layerSlice (op.apply xs) (min x y) y = retainedFragment op (layerSlice xs l r)) :
    Specification := by sorry
