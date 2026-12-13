-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_layer_reference_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:51:09.407238+00:00
-- url     : https://prove2.me/submissions/a402d083-5536-4eb3-a911-83891911f3e5

import Definitions.hex_c5.hex_c9.Def_DynApproxIdx_Main_NativeGoodParseLayerReferenceBounds
import Theorems.hex_dd.hex_fc.Thm_DynApproxIdx_Main_native_emitted_replacement_row_reference_bounds
import Theorems.hex_d1.hex_6e.Thm_DynApproxIdx_Main_native_parse_result_reference_bounds
import Theorems.hex_92.hex_57.Thm_DynApproxIdx_Main_native_parse_levels_reference_bounds_advance

open DynApproxIdx.Main.NativeGoodParseLayerReferenceBounds
open DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.OrderedNameTable

theorem solution : DynApproxIdx.Main.NativeGoodParseLayerReferenceBounds.Spec := by
  intro bits H xs p b wo wn root s d hholds hj horiginal hsnd hrows hresult hem
  have hEmitted := hem
  rcases hem with ⟨_, _, hpre, hpre', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hprefix : p.vocabulary <+: b.L'' := List.IsPrefix.trans hpre hpre'
  have hOldBound : ∀ e ∈ flatten p.current.original, e.2 < p.vocabulary.length := by
    intro e he
    have he' : e ∈ flatten (xs p.current.pass) := by simpa [horiginal] using he
    exact hholds p.current.pass hj e he'
  have hRowsBound : ∀ r ∈ DynApproxIdx.Main.NativeReplacementTree.namedRows b.newTable b.newRows,
      r.2 < b.L''.length :=
    DynApproxIdx.Main.native_emitted_replacement_row_reference_bounds p b wo wn root s d hEmitted
  have hresultBound : ∀ e ∈ flatten p.current.result, e.2 < b.L''.length := by
    rw [hresult, hrows]
    exact DynApproxIdx.Main.native_parse_result_reference_bounds p.current.original p.current.cut
      p.current.remove p.current.widths p.current.sides b.newTable b.newRows p.vocabulary b.L''
      hsnd hOldBound hprefix hRowsBound
  exact DynApproxIdx.Main.native_parse_levels_reference_bounds_advance H xs p.vocabulary b.L''
    p.current.pass p.current.result hholds hj hprefix hresultBound
