-- Prove2me | solution 1 for DynApproxIdx.Main.native_refresh_fringe_widths_preserving_journal
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:56:40.892593+00:00
-- url     : https://prove2.me/submissions/cf1b5356-2415-4405-a648-45e83cd303ba

import Definitions.hex_81.hex_32.Def_DynApproxIdx_Main_NativeRefreshJournaledFringes
import Theorems.hex_8a.hex_2e.Thm_DynApproxIdx_Main_native_refresh_substring_fringe_widths
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeOrderedLookup SignatureArena OrderedNameTable RangeTree.RAM
open NativeFringeLayerController NativeRefreshFringeWidths NativeSubstringArmExecution SubstringFringeView NativeRefreshJournaledFringes
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2600000
namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem idBound {L ss : List ParseSymbol} {ids : List ℕ} (h : spells L ids ss) (i : ℕ) (hi:i∈ids) : i<L.length := by
  induction h with
  | nil=>cases hi
  | cons hit tail ih=>
    rcases List.mem_cons.mp hi with rfl|later
    · exact (List.getElem?_eq_some_iff.mp hit).choose
    · exact ih later

private theorem copyOut {R wb top words : ℕ} (a : Invocation) (v : View) (s d : NatState) (L : List ParseSymbol) (t : Table)
    (l r : Slab) (outs:Outputs a top words R v s L t l r) (hl:128 ≤ a.header) (ll:128 ≤ l.start) (rl:128 ≤ r.start)
    (keep : ∀i,128 ≤ i → d.mem i=s.mem i) : Outputs a top words R v d L t l r := by
  obtain ⟨pre,model,trees,h3,l0,r0,p9,p10,p7,p8,cover⟩:=outs
  have move (b : Slab) (ss : List ParseSymbol) (h:b.stored s.mem L ss) (lo:128 ≤ b.start) : b.stored d.mem L ss :=
    ⟨arrChange h.1 (fun i near _=>keep _ (by omega)),h.2⟩
  have opt : optionPlaced a.job.base R (top+words) (d.put 50 (d.mem (a.header+4))) 50 t := by
    apply optTransport (top:=top+words) (later:=top+words) _ _ _ _ _ trees le_rfl
    · simpa [NatState.put] using keep (a.header+4) (by omega)
    · intro i near far
      rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega),keep _ near]
  exact ⟨pre,model,opt,(keep _ (by omega)).trans h3,move _ _ l0 ll,move _ _ r0 rl,(keep _ (by omega)).trans p9,
    (keep _ (by omega)).trans p10,(keep _ (by omega)).trans p7,(keep _ (by omega)).trans p8,cover⟩

theorem solution : NativeRefreshJournaledFringes.Spec := by
  intro σ w wb top words pc journal a v s L t left right P ω c outs before lo capW hl hc heap header lf rf cur journalFit r63 base widths wide here entry agrees
  let u:=s.put 18 journal
  have frame1 (i : ℕ) (h:i≠18) : u.mem i=s.mem i := putEq _ _ _ _ h
  have act1 : BEval (cap σ) NativeExecuteJournaledArm.save s 1 u := by
    change BEval _ _ _ _ (s.put 18 journal);rw [←cur];exact .set ⟨Or.inl (by decide),cur.trans_lt journalFit⟩
  have outU := copyOut (wb:=wb) a v s u L t left right outs hl lf.1 rf.1 (fun i lo=>frame1 _ (by omega))
  have beforeU : NativePatchRelay.widthPlane wb u.mem a.vocab := fun i x h=>(frame1 _ (by omega)).trans (before i x h)
  obtain ⟨z,tr,plane,l,r,zi,zo,frame⟩:=native_refresh_substring_fringe_widths.1 (cap σ) wb top words a v u L t left right outU
    beforeU lo capW hl hc (.inr header) lf rf ((frame1 63 (by decide)).trans r63)
    ((frame1 _ (by omega)).trans base) widths
  let d:=z.put 60 journal
  have r18 : z.mem 18=journal := (frame 18 (by decide) (fun j hj=>by omega)).trans (by simp [u,NatState.put])
  have act3 : BEval (cap σ) NativeExecuteJournaledArm.reload z 1 d := by
    change BEval _ _ _ _ (z.put 60 journal);rw [←r18];exact .set ⟨Or.inl (by decide),r18.trans_lt journalFit⟩
  have frame3 (i : ℕ) (h:i≠60) : d.mem i=z.mem i := putEq _ _ _ _ h
  have room : NativeRefreshJournaledFringes.program.room :=
    ⟨by simp [NativeExecuteJournaledArm.save,Cmd.room,Expr.need],native_refresh_substring_fringe_widths.2,by simp [NativeExecuteJournaledArm.reload,Cmd.room,Expr.need]⟩
  have act : BEval (cap σ) NativeRefreshJournaledFringes.program s (3*v.fringe+9) d := by
    change BEval _ _ _ (3*(v.left.length+v.right.length)+9) _
    rw [show 3*(v.left.length+v.right.length)+9=1+((3*(v.left.length+v.right.length)+7)+1) by omega]
    exact .seq act1 (.seq tr act3)
  obtain ⟨k,kt,point,link,inside,peak⟩:=native_command_link NativeRefreshJournaledFringes.program room σ w wide s d _ act P ω pc c entry here agrees
  obtain ⟨pre,model,trees,h3,l0,r0,p9,p10,p7,p8,coverage⟩:=outU
  have keepZ (i : ℕ) (nr:i∉NativeRefreshFringeWidths.touched) (rg:i < wb ∨ wb+L.length ≤ i) : z.mem i=u.mem i := by
    apply frame _ nr
    intro j hit
    have h : j<L.length := (List.mem_append.mp hit).elim (idBound l0.2.1 j) (idBound r0.2.1 j)
    omega
  have head (i : ℕ) : z.mem (a.header+i)=u.mem (a.header+i) :=
    keepZ _ (by simp [NativeRefreshFringeWidths.touched];omega) (.inr (by omega))
  have opt : optionPlaced a.job.base (cap σ) (top+words) (z.put 50 (z.mem (a.header+4))) 50 t := by
    apply optTransport (top:=top+words) (later:=top+words) _ _ _ _ _ trees le_rfl
    · simpa [NatState.put] using head 4
    · intro i near far
      rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega)]
      exact keepZ _ (by simp [NativeRefreshFringeWidths.touched];omega) (.inl (by omega))
  have outZ : Outputs a top words (cap σ) v z L t left right :=
    ⟨pre,model,opt,(head 3).trans h3,l,r,(head 9).trans p9,(head 10).trans p10,(head 7).trans p7,(head 8).trans p8,coverage⟩
  have outD:=copyOut (wb:=wb) a v z d L t left right outZ hl lf.1 rf.1 (fun i lo=>frame3 _ (by omega))
  have widthD : NativePatchRelay.widthPlane wb d.mem L := fun i x h=>(frame3 _ (by omega)).trans (plane i x h)
  refine ⟨k,d,kt,point,link,outD,widthD,link.input.trans (zi.trans agrees.input.symm),link.output.trans (zo.trans agrees.output.symm),
    (link.mem 60 (.inl (by decide))).trans (by simp [d,NatState.put]),?_,fun j hj=>(inside j hj).2.2,peak⟩
  intro i hi nr rg
  obtain ⟨n18,cl⟩ : i≠18 ∧ i∉NativeRefreshFringeWidths.touched := by simpa [NativeRefreshJournaledFringes.changed] using nr
  have n60 : i≠60 := fun h=>cl (by rw [h];decide)
  exact BitVec.eq_of_toNat_eq ((link.mem i hi).trans ((frame3 i n60).trans ((keepZ i cl rg).trans ((frame1 i n18).trans (agrees.mem i hi).symm))))
