-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_context_edge_from_global_reference_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:50:05.720658+00:00
-- url     : https://prove2.me/submissions/4206a735-90c9-40d7-9b26-2f680c64fa42

import Definitions.hex_f5.hex_da.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeFromGlobalReferenceBounds
import Theorems.hex_51.hex_f0.Thm_DynApproxIdx_Main_native_good_prepared_context_edge_vocabulary_from_references

open DynApproxIdx.Main.NativeGoodPreparedContextEdgeFromGlobalReferenceBounds
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeFaithfulExtend
open DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.PreparedParseContexts

theorem solution : DynApproxIdx.Main.NativeGoodPreparedContextEdgeFromGlobalReferenceBounds.Spec := by
  intro ops arenas D H top U rows xs dones decs names state L j i himage hbounds hj hname id hid
  have hfaith : ∀ t ∈ xs j,
      DynApproxIdx.Main.PreparedParseContexts.faithful (ops j) (decs j) (names j)
        (DynApproxIdx.Main.SignatureArena.encode t) := by
    rcases himage.1.1.levels j hj with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfaith⟩
    exact hfaith
  exact DynApproxIdx.Main.native_good_prepared_context_edge_vocabulary_from_references
    (ops j) (xs j) (decs j) (names j) L i hfaith
    (fun e he => hbounds j hj e he) hname id hid
