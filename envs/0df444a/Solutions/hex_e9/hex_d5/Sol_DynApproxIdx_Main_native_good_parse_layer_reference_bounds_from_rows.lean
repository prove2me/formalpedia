-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_layer_reference_bounds_from_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:07:24.243546+00:00
-- url     : https://prove2.me/submissions/f44f092f-9ab7-47c1-8a75-6a6c3e6035a7

import Definitions.hex_82.hex_f1.Def_DynApproxIdx_Main_NativeGoodParseLayerReferenceBoundsFromRows
import Theorems.hex_cc.hex_c7.Thm_DynApproxIdx_Main_native_spliced_rows_reference_bounds
import Theorems.hex_92.hex_57.Thm_DynApproxIdx_Main_native_parse_levels_reference_bounds_advance

open DynApproxIdx.Main.NativeGoodParseLayerReferenceBoundsFromRows
open DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.OrderedNameTable

theorem solution : DynApproxIdx.Main.NativeGoodParseLayerReferenceBoundsFromRows.Spec := by
  intro H xs global global' p hholds hj horiginal hsnd hprefix rowsBound
  have hOldBound : ∀ e ∈ flatten p.current.original, e.2 < global.length := by
    intro e he
    have he' : e ∈ flatten (xs p.current.pass) := by simpa [horiginal] using he
    exact hholds p.current.pass hj e he'
  have hresultBound : ∀ e ∈ flatten p.current.result, e.2 < global'.length := by
    change ∀ e ∈ flatten (splice orderOps p.current.original p.current.cut p.current.remove
      (build p.current.widths p.current.sides p.current.rows)), e.2 < global'.length
    exact DynApproxIdx.Main.native_spliced_rows_reference_bounds p.current.original p.current.cut
      p.current.remove p.current.widths p.current.sides p.current.rows global global' hsnd hOldBound
      hprefix rowsBound
  exact DynApproxIdx.Main.native_parse_levels_reference_bounds_advance H xs global global'
    p.current.pass p.current.result hholds hj hprefix hresultBound
