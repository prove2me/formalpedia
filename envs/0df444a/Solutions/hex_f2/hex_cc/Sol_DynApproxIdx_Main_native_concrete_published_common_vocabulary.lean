-- Prove2me | solution 1 for DynApproxIdx.Main.native_concrete_published_common_vocabulary
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:00:15.976872+00:00
-- url     : https://prove2.me/submissions/26765117-2137-4004-b10f-65087fa2df83

import Definitions.hex_c2.hex_46.Def_DynApproxIdx_Main_NativeConcretePublishedCommonVocabulary
import Theorems.hex_44.hex_21.Thm_DynApproxIdx_Main_native_concrete_published_plan_rows
import Theorems.hex_28.hex_1f.Thm_DynApproxIdx_Main_native_concrete_rows_decode_spelling

open DynApproxIdx.Main
open NativeConcretePublishedCommonVocabulary NativeConcretePublishedPlanRows NativeConcretePlanPatchRows
open NativeConcreteRowsDecodeSpelling NativeExecuteEditLayer NativeFinishEditPatch
open NativeReplacementTree NativeFaithfulExtend NumericParsePass

private theorem preserveSpells {L L' : List ParseSymbol} (pre : L <+: L') {ids ws}
    (h : spells L ids ws) : spells L' ids ws := by
  apply h.imp
  intro i x eq
  obtain ⟨suffix, rfl⟩ := pre
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).1, eq]

theorem solution : NativeConcretePublishedCommonVocabulary.Spec := by
  intro bits p so sn wo wn root Lmid Lnew s d hemitted
  have holdTarget : p.patch.old = p.left.target p.edges := by
    cases hOp : p.op <;> simp [hOp, NativeExecuteEditLayer.Plan.patch, NativeExecuteEditLayer.Plan.left,
      NativeExecuteEditLayer.Plan.edges,
      NativeEmitParentPatch.window, NativeExecutePatchPair.WindowData.target,
      NativeEmitParentPatch.edges, NativePatchEmission.op, NativeParseInfo.kind, LocalParseSplice.lift]
  have hnewTarget : p.patch.new = p.right.target p.edges := by
    cases hOp : p.op <;> simp [hOp, NativeExecuteEditLayer.Plan.patch, NativeExecuteEditLayer.Plan.right,
      NativeExecuteEditLayer.Plan.edges,
      NativeEmitParentPatch.window, NativeExecutePatchPair.WindowData.target,
      NativeEmitParentPatch.edges, NativePatchEmission.op, NativeParseInfo.kind, LocalParseSplice.lift]
  have hrows := native_concrete_published_plan_rows p so sn wo wn root Lmid Lnew s d holdTarget hnewTarget hemitted
  rcases hemitted with ⟨_,_,_,hprefix,_,_,_,_,_,_,_,_,_,_,_,hspellOld,hspellNew,_,_,_,_⟩
  have hold : (oldRows p).map (fun r => vocDec Lnew r.2) = p.patch.old := by
    have hspell := preserveSpells hprefix hspellOld
    exact native_concrete_rows_decode_spelling p.dictionary (p.left.rows p.edges p.current.sides)
      Lnew p.patch.old hspell
  exact ⟨hold, hrows.2⟩
