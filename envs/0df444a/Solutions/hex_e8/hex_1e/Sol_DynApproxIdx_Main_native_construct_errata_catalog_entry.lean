-- Prove2me | solution 1 for DynApproxIdx.Main.native_construct_errata_catalog_entry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:38.981083+00:00
-- url     : https://prove2.me/submissions/4b49fb70-06b9-4ff9-afc5-2fee46b41c85

import Definitions.hex_36.hex_48.Def_DynApproxIdx_Main_NativeConstructErrataEntry
import Theorems.hex_f4.hex_f1.Thm_DynApproxIdx_Main_native_materialize_errata_payload
import Theorems.hex_f6.hex_c0.Thm_DynApproxIdx_Main_native_publish_errata_payload
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeConstructErrataEntry DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativePublishTerminalCatalog (Entry)
open DynApproxIdx.Main.NativeCatalogSliceBatch (Task capacity Live result)
open DynApproxIdx.Main.NativeErrataPayload (tasks material pieces)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data window extent)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem loadOwner {R : ℕ} (x : Entry) (s : NatState)
    (lo : 128 ≤ x.key.descriptor) (hi : x.key.descriptor+4 < R) (regIn : s.mem 33=x.key.descriptor)
    (value : s.mem (x.key.descriptor+3)=x.owner) (fit : x.owner < R) :
    ∃ d,BEval R ownerLoad s 1 d ∧ d.mem 15=x.owner ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠15 → d.mem j=s.mem j := by
  let d:=s.put 15 x.owner
  have addr : (reg 33+Expr.lit 3).eval s.mem=x.key.descriptor+3 := by
    change s.mem 33+3=_
    rw [regIn]
  have e : (NativeCatalogSliceTask.member 33 3).eval s.mem=x.owner := (congrArg s.mem addr).trans value
  have small : (NativeCatalogSliceTask.member 33 3).small R s.mem := by
    refine ⟨⟨⟨Or.inl (by decide),?_⟩,?_⟩,?_,?_⟩
    · omega
    · change 3 < R
      omega
    · rw [addr]
      exact Or.inr (by omega)
    · rw [addr,value]
      exact fit
  have run : BEval R ownerLoad s 1 d := by
    change BEval R ownerLoad s 1 (s.put 15 x.owner)
    rw [←e]
    exact .set small
  exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun j no=>by simp [d,NatState.put,Function.update_of_ne no]⟩

private theorem outStats {back R dst n s} (ts : List Task)
    (all : ∀ t∈ts, Live back R dst n s t) :
    (result back ts).length ≤ capacity ts ∧
    ∀ x∈result back ts,NativeAnchorKeyCompare.endpoint back x.doc.word.length x.start x.size := by
  induction ts with
  | nil => exact ⟨by simp [result,capacity],by simp [result]⟩
  | cons t ts ih =>
    have here:=all t (List.mem_cons_self ..)
    have use:=native_materialize_catalog_slice_window.1 back t.slices t.lo t.hi here.ends.1
      (fun x mem=>(here.slices x mem).1)
    have rest:=ih (fun u mem=>all u (List.mem_cons_of_mem _ mem))
    change (window back t.slices t.lo t.hi++result back ts).length ≤ t.slices.length+capacity ts ∧ _
    refine ⟨by rw [List.length_append];exact Nat.add_le_add use.2.1 rest.1,?_⟩
    intro x h
    change x∈window back t.slices t.lo t.hi++result back ts at h
    rcases List.mem_append.mp h with l | r
    · exact use.2.2 x l
    · exact rest.2 x r

theorem solution : NativeConstructErrataEntry.Spec := by
  constructor
  · intro back R table dst depth row link ref src form s ready ts out entry
    have low:=ready.build.tableLo
    have dlo:=ready.build.dstLo
    have dhi:=ready.build.dstHi
    have hsrc:=ready.keySpan.1
    have ⟨countBound,valid⟩:=outStats ts (fun t mem=>(ready.build.sources t mem).1)
    change out.length ≤ capacity ts at countBound
    dsimp only [ts] at countBound
    obtain ⟨i,a,ib,run,vs,num,ip,ot,preserve⟩:=native_materialize_errata_payload.2.1
      back R table dst depth ref src.key (pieces form) s ready.build
    have fromAddr : a.mem 33=src.key.descriptor :=
      (preserve 33 (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans ready.sourceReg
    have ownerA : a.mem (src.key.descriptor+3)=src.owner := by
      have off : src.key.descriptor+3 ∉ NativeCatalogSliceBatch.scratch := by
        simp [NativeCatalogSliceBatch.scratch,NativeCatalogSliceWindow.scratch]
        omega
      exact (preserve _ (by omega) off ready.ownerTable ready.ownerDest).trans (ready.ownerAt 3 (by change 3 < 4;decide))
    obtain ⟨u,prep,u15,ui,uo,hold⟩:=loadOwner src a hsrc ready.keySpan.2 fromAddr ownerA ready.owner
    have old (j : ℕ) (np : j≠15) (n9 : j≠9) (ns : j∉NativeCatalogSliceBatch.scratch) (jl : j < 128) :
        u.mem j=s.mem j :=
      (hold j np).trans (preserve j n9 ns (Or.inl (by omega)) (Or.inl (by omega)))
    have separate : (dst+6*out.length ≤ row ∨ row+4 ≤ dst) ∧ (link < row ∨ row+4 ≤ link) ∧
        (link < dst ∨ dst+6*out.length ≤ link) := by
      obtain ⟨a,b,c⟩:=ready.separate
      exact ⟨by omega,b,by omega⟩
    have good : NativePublishErrataPayload.Input back R row link dst src.owner out u := by
      refine ⟨dlo,by omega,ready.header.1,ready.header.2,ready.reference.1,ready.reference.2,
        ready.owner,separate,ready.extentFit,valid,?_,?_⟩
      · intro j hj
        exact (hold _ (by omega)).trans (vs j hj)
      · exact ⟨(old 10 (by decide) (by decide) (by decide) (by decide)).trans ready.build.dstReg,
          (hold 12 (by decide)).trans num,(old 14 (by decide) (by decide) (by decide) (by decide)).trans ready.rowReg,
          u15,(old 16 (by decide) (by decide) (by decide) (by decide)).trans ready.linkReg⟩
    obtain ⟨d,endRun,desc,atLink,vec,di,doo,frame⟩:=native_publish_errata_payload.1
      back R row link dst src.owner out u good
    refine ⟨i+(1+(3*out.length+8)),d,?_,.seq run (.seq prep endRun),desc,atLink,vec,
      di.trans (ui.trans ip),doo.trans (uo.trans ot),?_⟩
    · change i ≤ 15*capacity ts+16*(pieces form).length+4 at ib
      dsimp only [ts] at ib ⊢
      omega
    · intro j no refOff rowOff tableOff dstOff
      have sc : j≠9 ∧ j≠15 ∧ j≠17 ∧ j≠18 ∧ j∉NativeCatalogSliceBatch.scratch := by
        simpa [scratch,not_or] using no
      exact (frame j sc.2.2.1 sc.2.2.2.1 refOff rowOff).trans
        ((hold j sc.2.1).trans (preserve j sc.1 sc.2.2.2.2 tableOff dstOff))
  · intro back form
    have load : ownerLoad.room := by dsimp [ownerLoad,NativeCatalogSliceTask.member,Cmd.room,Expr.need];decide
    exact ⟨native_materialize_errata_payload.2.2 back (pieces form),load,native_publish_errata_payload.2⟩
