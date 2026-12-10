-- Prove2me | solution 1 for DynApproxIdx.Main.native_decode_measured_edit_tree
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:38:46.810532+00:00
-- url     : https://prove2.me/submissions/c91b66e7-9a68-4ab0-a3ef-ac121ba8c131

import Definitions.hex_2c.hex_f3.Def_DynApproxIdx_Main_NativeDecodeEditTree
import Theorems.hex_6c.hex_00.Thm_DynApproxIdx_Main_measured_sequence_relabelling
open DynBrooks DynApproxIdx.Main NativeExecuteEditLayer NativeFinishEditPatch MeasuredSequence MeasuredParseEndpoints OrderedNameTable NativeEditLayerMeaning
set_option maxHeartbeats 3200000

private theorem word (p : Plan) (t : Node) :
  (MeasuredSequenceRelabelling.tree (ops p.op) (fun v : Entry=>p.decode v.2) t).contents=NativeContextRead.word p.decode (SignatureArena.encode t) := by
  induction t with
  | leaf x m => obtain ⟨k,id⟩:=x;rfl
  | two h n m a b ha hb =>
    change (MeasuredSequenceRelabelling.tree (ops p.op) (fun v : Entry=>p.decode v.2) a).contents++
      (MeasuredSequenceRelabelling.tree (ops p.op) (fun v : Entry=>p.decode v.2) b).contents=_
    rw [ha,hb];rfl
  | three h n m a b c ha hb hc =>
    simp [MeasuredSequenceRelabelling.tree,Tree.contents,NativeContextRead.word,SignatureArena.encode,ha,hb,hc,List.append_assoc]

private theorem decoded (p : Plan) (tree : Table) (sound : Sound orderOps tree) : Sound (ops p.op) (asMeasured p tree) ∧
    flatten (asMeasured p tree)=NativeEditFringes.sequence p.decode (DualPatchFringes.form tree) := by
  cases tree with
  | none => exact ⟨by simp [Sound,asMeasured,MeasuredSequenceRelabelling.seq],rfl⟩
  | some t =>
    let label:=fun v : Entry=>p.decode v.2
    have rel := measured_sequence_relabelling orderOps (ops p.op) label
    have tSound : Good orderOps t.height t := sound t (by simp)
    have good : Good (ops p.op) ((MeasuredSequenceRelabelling.tree (ops p.op) label t).height)
        (MeasuredSequenceRelabelling.tree (ops p.op) label t) := (rel.1 t).1.symm ▸ rel.2.1 tSound
    refine ⟨?_,?_⟩
    · simpa [Sound,asMeasured,MeasuredSequenceRelabelling.seq] using good
    · simpa [flatten,asMeasured,MeasuredSequenceRelabelling.seq,NativeEditFringes.sequence,DualPatchFringes.form,label] using word p t

theorem solution : NativeDecodeEditTree.Spec := by
  refine ⟨decoded,?_⟩
  intro p e sound cut old new size remove rows
  obtain ⟨s,w⟩:=decoded p p.current.original sound
  exact ⟨s,w,cut,old,new,size,remove,rows⟩
