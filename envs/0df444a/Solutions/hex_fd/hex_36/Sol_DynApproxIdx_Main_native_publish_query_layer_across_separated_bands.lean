-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_query_layer_across_separated_bands
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:12:37.142077+00:00
-- url     : https://prove2.me/submissions/e6a9d47c-199a-4e47-ae40-d58bd9630ca9

import Definitions.hex_59.hex_76.Def_DynApproxIdx_Main_NativeContinueSeparatedQueryFrame
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_81.hex_5e.Thm_DynApproxIdx_Main_native_publish_measured_temporary_parse_row
import Theorems.hex_39.hex_16.Thm_DynApproxIdx_Main_native_next_parse_patch_relay

open DynApproxIdx.Main DynApproxIdx.Main.NativeContinueSampledQueryLayer DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAddress rowAt)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NumericParsePass (Item pack spells)
open DynApproxIdx.Main.NativeNumericBatch (named)
open DynApproxIdx.Main.NativeReplacementTree (namedRows)
open DynApproxIdx.Main.NativePatchRelay (widthPlane)

set_option maxHeartbeats 2100000

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

private theorem idsBoth (t : OrderedNameTable.Table) (rs : List Item) :
    NativePatchRelay.ids (namedRows t rs)=(pack t rs).1 := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>
    change (NumericParsePass.put t x).1::NativePatchRelay.ids (namedRows (NumericParsePass.put t x).2 xs)=_
    rw [ih]
    rfl

private theorem relayLen (t : OrderedNameTable.Table) (rs : List Item) : (namedRows t rs).length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,List.length_cons,ih]

private theorem idsFit {L l : List ParseSymbol} {ids : List ℕ} (named : spells L ids l) :
    ∀i∈ids,i<L.length := by
  induction named with
  | nil => simp
  | @cons i x ids xs look _ ih =>
    intro j h
    rcases List.mem_cons.mp h with rfl|hs
    · exact (List.getElem?_eq_some_iff.mp look).1
    · exact ih j hs

theorem solution : NativeContinueSeparatedQueryFrame.Spec := by
  constructor
  · intro R f D j last q wb dst limit dict r w side t rows L L' syms s ready
    obtain ⟨floor,fLow,fBound,eFit,limitFit,dictFit⟩:=ready.room
    obtain ⟨frame,initial,saved,plan⟩:=ready.frameAt
    obtain ⟨rowLow,rowFit,rowWords,pop⟩:=ready.row
    obtain ⟨root,count⟩:=ready.root
    obtain ⟨layout,extent⟩:=ready.relay
    obtain ⟨sep,rowFrame,dstFrame,widthFrame,widthApart,sideApart⟩:=ready.isolated
    obtain ⟨model,extension,model',spell',spans',size⟩:=ready.keys
    let rowPtr:=rowAddress D j
    have pointerFit : rowPtr<R := by change rowPtr+5<R at rowFit;omega
    have want : rowPtr+5 ≤ q ∧ rowPtr+5 ≤ dst := by
      simpa only [le_min_iff] using sep
    have sideFit : r.side<R := ready.row.2.2.1 _ (by simp [PassRow.words])
    have compFit : r.companion<R := ready.row.2.2.1 _ (by simp [PassRow.words])
    have nFit : r.population<R := ready.row.2.2.1 _ (by simp [PassRow.words])
    obtain ⟨a,stepA,aRegs,af,ai,ao,heapA⟩:=native_save_and_restore_errata_call_frame.2.1
      R f 0 [46,48] [r.side,r.companion] s fLow (by simp;omega) frame rfl (by decide)
      (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> assumption) (by simpa using initial)
    have oneWord : wordsAt a.mem (f+4) [dict] := by
      intro i hi
      have z : i=0 := by simp at hi;omega
      subst i
      simpa using (heapA (f+4) (by simp;omega)).trans saved
    obtain ⟨b,stepB,bRegs,bf,bi,bo,heapB⟩:=native_save_and_restore_errata_call_frame.2.1
      R f 4 [50] [dict] a fLow (by simp;omega) af rfl (by decide) (by decide)
      (by simpa) oneWord
    have throughB (i : ℕ) (h : 128 ≤ i) : b.mem i=s.mem i :=
      (heapB _ (by simp;omega)).trans (heapA _ (by simp;omega))
    have fourWords : wordsAt b.mem (f+17) [rowPtr,last,wb,dst] := by
      intro i hi
      refine (throughB _ (by omega)).trans ?_
      have orig := plan i (by simp at hi ⊢;omega)
      have choice : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by simp at hi;omega
      rcases choice with rfl|rfl|rfl|rfl <;> exact orig
    obtain ⟨c,stepC,cRegs,cf,ci,co,heapC⟩:=native_save_and_restore_errata_call_frame.2.1
      R f 17 [62,60,47,58] [rowPtr,last,wb,dst] b fLow (by simp;omega) bf rfl (by decide) (by decide)
      (by intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl
          · exact pointerFit
          · exact eFit
          · have := layout.widthHi;omega
          · have := layout.targetHi;omega) fourWords
    have bound : BEval R bind s 7 c := .seq stepA (.seq stepB stepC)
    have throughC (i : ℕ) (h : 128 ≤ i) : c.mem i=s.mem i := (heapC _ (by simp;omega)).trans (throughB i h)
    have c62 : c.mem 62=rowPtr := cRegs 0 62 rowPtr rfl rfl
    have c60 : c.mem 60=last := cRegs 1 60 last rfl rfl
    have c47 : c.mem 47=wb := cRegs 2 47 wb rfl rfl
    have c58 : c.mem 58=dst := cRegs 3 58 dst rfl rfl
    have c46 : c.mem 46=r.side := (heapC _ (by decide)).trans ((heapB _ (by decide)).trans (aRegs 0 46 _ rfl rfl))
    have c48 : c.mem 48=r.companion := (heapC _ (by decide)).trans ((heapB _ (by decide)).trans (aRegs 1 48 _ rfl rfl))
    have c50 : c.mem 50=dict := (heapC _ (by decide)).trans (bRegs 0 50 _ rfl rfl)
    have c54 : c.mem 54=r.source := (heapC _ (by decide)).trans ((heapB _ (by decide)).trans ((heapA _ (by decide)).trans root))
    have measured : (r.source=0 ∧ r.population=0) ∨ (128 ≤ r.source ∧ c.mem (r.source+12)=r.population) := by
      rcases count with h|⟨low,atCount⟩
      · exact .inl h
      · exact .inr ⟨low,(throughC _ (by omega)).trans atCount⟩
    obtain ⟨u,published,row,ui,uo,heapU⟩:=native_publish_measured_temporary_parse_row.1 R D j r c
      ⟨⟨rowLow,rowFit,floor⟩,rowWords,⟨c62,c54,c46,c48⟩,measured⟩
    have before (i : ℕ) (lo : i<rowPtr) (ne : i≠5) : u.mem i=c.mem i := heapU i ne (.inl lo)
    have after (i : ℕ) (hi : rowPtr+5 ≤ i) : u.mem i=s.mem i :=
      (heapU i (by change 128 ≤ rowPtr at rowLow;omega) (.inr hi)).trans (throughC i (by change 128 ≤ rowPtr at rowLow;omega))
    have low (i : ℕ) (loc : i<64) (ne : i≠5) : u.mem i=c.mem i := before _ (by change 128 ≤ rowPtr at rowLow;omega) ne
    have endVal : u.mem 60=last := (low _ (by decide) (by decide)).trans c60
    have rowVal : u.mem 62=rowPtr := (low _ (by decide) (by decide)).trans c62
    have population : u.mem (rowPtr+1)=r.population := row ⟨1,by decide⟩
    let v:=u.put 61 q
    have locate : BEval R cursor u 1 v := by
      have eq : (.load (reg 62+1) : Expr).eval u.mem=r.population := by
        change u.mem (u.mem 62+1)=r.population
        rw [rowVal,population]
      have result : (reg 60-6*Expr.load (reg 62+1)).eval u.mem=q := by
        change u.mem 60-6*(.load (reg 62+1) : Expr).eval u.mem=q
        rw [endVal,eq,pop,←extent]
        omega
      change BEval R (.set 61 _) u 1 (u.put 61 q)
      rw [←result]
      have small : (.load (reg 62+1) : Expr).small R u.mem := by
        refine ⟨⟨⟨.inl (by decide),rowVal.symm ▸ pointerFit⟩,by change 1<R;omega⟩,.inr ?_,?_⟩
        · change 128 ≤ u.mem 62+1
          rw [rowVal];change 128 ≤ rowPtr at rowLow;omega
        · change (.load (reg 62+1) : Expr).eval u.mem < R
          rw [eq];exact nFit
      exact .set ⟨⟨.inl (by decide),endVal.symm ▸ eFit⟩,by change 6<R;omega,small⟩
    have keepV (i : ℕ) (no : i≠61) : v.mem i=u.mem i := updateAway _ _ _ _ no
    have highV (i : ℕ) (hi : rowPtr+5 ≤ i) : v.mem i=s.mem i :=
      (keepV _ (by change 128 ≤ rowPtr at rowLow;omega)).trans (after i hi)
    have v46 : v.mem 46=r.side := (keepV _ (by decide)).trans ((low _ (by decide) (by decide)).trans c46)
    have v47 : v.mem 47=wb := (keepV _ (by decide)).trans ((low _ (by decide) (by decide)).trans c47)
    have v58 : v.mem 58=dst := (keepV _ (by decide)).trans ((low _ (by decide) (by decide)).trans c58)
    have v60 : v.mem 60=q+6*rows.length := (keepV _ (by decide)).trans (endVal.trans extent.symm)
    have v61 : v.mem 61=q := updateAt _ _ _
    have src : wordsAt v.mem q (named w t rows) := fun i hi=>(highV _ (by omega)).trans (ready.source i hi)
    have heapOutside (i : ℕ) (g : 128 ≤ i) (apart : i < rowPtr ∨ rowPtr+5 ≤ i) : v.mem i=s.mem i :=
      (keepV _ (by omega)).trans ((heapU _ (by omega) apart).trans (throughC _ g))
    have bits : ∀id∈(pack t rows).1,v.mem (r.side+id)=NativePatchRelay.bit side id := by
      intro id h
      have idx := idsFit spell' id h
      have lo := layout.bitsLo
      exact (heapOutside _ (by omega) (by omega)).trans (ready.bits id h)
    have widths : widthPlane wb v.mem L := by
      intro i l h
      have idx := (List.getElem?_eq_some_iff.mp h).1
      have le := extension.length_le
      have lo := layout.widthLo
      exact (heapOutside _ (by omega) (by omega)).trans (ready.widths i l h)
    obtain ⟨y,relayed,yi,yo,nextTail,nextSource,_,buffer,widthPlane',keepY⟩:=native_next_parse_patch_relay.2 R q dst wb r.side
      w side t rows L L' syms v model extension model' spell' spans' layout size widths bits src v46 v47 v58 v60 v61
    have notIds (i : ℕ) (apart : i < wb ∨ wb+L'.length ≤ i) : ∀id∈NativePatchRelay.ids (namedRows t rows),i≠wb+id := by
      rw [idsBoth]
      intro id belongs
      have h := idsFit spell' id belongs
      omega
    have untouched (i : ℕ) (outside : i < dst ∨ dst+3*rows.length ≤ i) (apart : i < wb ∨ wb+L'.length ≤ i)
        (ordinary : i∉NativePatchRelay.regs) : y.mem i=v.mem i :=
      keepY i ordinary (by rw [relayLen];exact outside) (notIds i apart)
    have stillRow : rowAt y.mem D j r := by
      intro i
      have ij : rowPtr+i.val < rowPtr+5 := by omega
      have beyond : 128 ≤ rowPtr+i.val := by change 128 ≤ rowPtr at rowLow;omega
      change y.mem (rowPtr+i.val)=_
      rw [untouched _ (.inl (by omega)) (by omega) (by simp [NativePatchRelay.regs];omega),
        keepV _ (by omega)]
      exact row i
    have y50 : y.mem 50=dict := (untouched _ (.inl (by have := layout.targetLo;omega)) (.inl (by have := layout.widthLo;omega))
      (by decide)).trans ((keepV _ (by decide)).trans ((low _ (by decide) (by decide)).trans c50))
    have y62 : y.mem 62=rowPtr := (untouched _ (.inl (by have := layout.targetLo;omega)) (.inl (by have := layout.widthLo;omega))
      (by decide)).trans ((keepV _ (by decide)).trans rowVal)
    have y63 : y.mem 63=f := (untouched _ (.inl (by have := layout.targetLo;omega)) (.inl (by have := layout.widthLo;omega))
      (by decide)).trans ((keepV _ (by decide)).trans ((low _ (by decide) (by decide)).trans cf))
    have yEnd : y.mem (f+21)=limit := by
      rw [untouched _ (.inr (by omega)) (.inr (by omega)) (by simp [NativePatchRelay.regs];omega),
        highV _ (by omega)]
      have eq := plan 4 (by simp)
      change s.mem (f+21)=limit at eq
      exact eq
    let a':=y.put 59 limit
    let d:=a'.put 60 limit
    have init : BEval R (.set 59 (.load (reg 63+21))) y 1 a' := by
      have eq : (.load (reg 63+21) : Expr).eval y.mem=limit := by change y.mem (y.mem 63+21)=limit;rw [y63,yEnd]
      change BEval R (.set 59 _) y 1 (y.put 59 limit)
      rw [←eq]
      refine .set ⟨⟨⟨.inl (by decide),y63.symm ▸ (by omega : f<R)⟩,by change 21<R;omega⟩,
        .inr (by change 128 ≤ y.mem 63+21;omega),?_⟩
      change (.load (reg 63+21) : Expr).eval y.mem < R
      rw [eq];exact limitFit
    have a59 : a'.mem 59=limit := updateAt _ _ _
    have endCode : BEval R nextEnd y 2 d := by
      have lastStep : BEval R (.set 60 (reg 59)) a' 1 d := by
        change BEval R _ a' 1 (a'.put 60 limit)
        rw [←show (reg 59).eval a'.mem=limit from a59]
        exact .set ⟨.inl (by decide),a59.symm ▸ limitFit⟩
      exact .seq init lastStep
    have lastHeap (i : ℕ) (no : i≠59) (nt : i≠60) : d.mem i=y.mem i :=
      (updateAway _ _ _ _ nt).trans (updateAway _ _ _ _ no)
    have finalRun : BEval R (program r.half) s (10*rows.length+20) d := by
      rw [show 10*rows.length+20=7+(7+(1+((10*rows.length+3)+2))) by omega]
      exact .seq bound (.seq published (.seq locate (.seq relayed endCode)))
    refine ⟨d,finalRun,?_,?_,?_,(lastHeap _ (by decide) (by decide)).trans y50,
      (lastHeap _ (by decide) (by decide)).trans nextTail,(lastHeap _ (by decide) (by decide)).trans nextSource,
      (updateAway _ _ _ _ (by decide)).trans a59,updateAt _ _ _,(lastHeap _ (by decide) (by decide)).trans y62,(lastHeap _ (by decide) (by decide)).trans y63,
      yi.trans (ui.trans (ci.trans (bi.trans ai))),yo.trans (uo.trans (co.trans (bo.trans ao))),?_⟩
    · intro i
      change d.mem (rowPtr+i.val)=_
      have lo : 128 ≤ rowPtr+i.val := by change 128 ≤ rowPtr at rowLow;omega
      exact (lastHeap _ (by omega) (by omega)).trans (stillRow i)
    · intro i l look
      have lo := layout.widthLo
      exact (lastHeap _ (by omega) (by omega)).trans (widthPlane' i l look)
    · intro i hi
      have lo := layout.targetLo
      exact (lastHeap _ (by omega) (by omega)).trans (buffer i hi)
    · intro i safe
      obtain ⟨regs,relayRegs,rowSafe,targetSafe,widthSafe⟩:=safe
      simp only [NativeContinueSeparatedQueryFrame.regs,List.mem_cons,List.mem_nil_iff,or_false,not_or] at regs
      have n5 := regs.1
      have n46 := regs.2.1
      have n47 := regs.2.2.1
      have n48 := regs.2.2.2.1
      have n50 := regs.2.2.2.2.1
      have n58 := regs.2.2.2.2.2.1
      have n59 := regs.2.2.2.2.2.2.1
      have n60 := regs.2.2.2.2.2.2.2.1
      have n61 := regs.2.2.2.2.2.2.2.2.1
      have n62 := regs.2.2.2.2.2.2.2.2.2
      have all := keepY i relayRegs (by rw [relayLen];exact targetSafe) (by rwa [idsBoth])
      exact (lastHeap i n59 n60).trans (all.trans ((keepV i n61).trans ((heapU i n5 rowSafe).trans
        ((heapC i (by simp [n62,n60,n47,n58])).trans ((heapB i (by simp [n50])).trans (heapA i (by simp [n46,n48])))))))
  · intro half
    have slots0 := (native_save_and_restore_errata_call_frame.2.2 0 [46,48] (by decide)).2
    have slots4 := (native_save_and_restore_errata_call_frame.2.2 4 [50] (by decide)).2
    have slots17 := (native_save_and_restore_errata_call_frame.2.2 17 [62,60,47,58] (by decide)).2
    have bindRoom : bind.room := ⟨slots0,slots4,slots17⟩
    exact ⟨bindRoom,native_publish_measured_temporary_parse_row.2 half,by dsimp [cursor,Cmd.room,Expr.need];decide,
      native_next_parse_patch_relay.1.2,by dsimp [nextEnd,Cmd.room,Expr.need];decide⟩
