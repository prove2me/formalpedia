-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_scoped_query_layer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:00:02.661615+00:00
-- url     : https://prove2.me/submissions/bb5f2106-82b4-494c-88e8-90d55637601f

import Definitions.hex_e1.hex_97.Def_DynApproxIdx_Main_NativePublishScopedQueryLayer
import Theorems.hex_21.hex_2f.Thm_DynApproxIdx_Main_native_retain_scoped_query_layer_words
import Theorems.hex_95.hex_ef.Thm_DynApproxIdx_Main_native_transport_measured_tree_result
import Theorems.hex_44.hex_8e.Thm_DynApproxIdx_Main_native_run_query_layer_with_intermediate_frames
import Theorems.hex_fd.hex_36.Thm_DynApproxIdx_Main_native_publish_query_layer_across_separated_bands
import Theorems.hex_ed.hex_9a.Thm_DynApproxIdx_Main_native_measure_sampled_query_layer_population
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativePublishFramedQueryLayer
open DynApproxIdx.Main.NativePublishScopedQueryLayer
open DynApproxIdx.Main.NativeRunAndPublishQueryLayer (turn row half publishCmd)
open DynApproxIdx.Main.NativeRunFramedQueryLayer (sample)
open DynApproxIdx.Main.NativeMaterializeLayerSide (updates)
open DynApproxIdx.Main.NativeNumericFormation (items wordsAt)
open DynApproxIdx.Main.NativeNumericBatch (wordCharge)
open DynApproxIdx.Main.NativeReplacementTree (namedRows)
open DynApproxIdx.Main.OrderedNameTable (Table count)
open DynApproxIdx.Main.NativeAllQuerySides (visit)
open DynApproxIdx.Main.NativeLazyParseSide (Cache cached cell)
open DynApproxIdx.Main.TemporarySideJournal (observe logAt)
open DynApproxIdx.Main.SignatureArena (Bin encode placed optionPlaced)
open DynApproxIdx.Main.NumericParsePass (pack)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAddress rowAt)
open DynApproxIdx.Main.NativePatchRelay (widthPlane)
set_option maxHeartbeats 2600000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem narrowRelay {R q dst wb sb n N M : ℕ} (a : NativePatchRelay.Layout R q dst wb sb n N) (le : M ≤ N) :
    NativePatchRelay.Layout R q dst wb sb n M := by
  refine ⟨a.sourceLo,a.targetLo,a.widthLo,a.bitsLo,a.sourceHi,a.targetHi,?_,?_,a.inputOutput,?_,?_,?_,?_⟩
  · have := a.widthHi;omega
  · have := a.bitsHi;omega
  · have := a.inputWidth;unfold NativePatchRelay.sep at *;omega
  · have := a.outputWidth;unfold NativePatchRelay.sep at *;omega
  · have := a.outputBits;unfold NativePatchRelay.sep at *;omega
  · have := a.widthBits;unfold NativePatchRelay.sep at *;omega

private theorem rootFloor {R B top p : ℕ} {m : ℕ→ℕ} (x : Bin)
    (loc : placed B R top m p x) : ∀j∈SignatureProvenance.roots m p x,128 ≤ j := by
  induction x generalizing p with
  | tip k id =>
    intro j h
    change j∈({p} : Finset ℕ) at h
    exact (Finset.mem_singleton.mp h).symm ▸ loc.1
  | fork deg a b ha hb =>
    intro j h
    change j∈insert p (SignatureProvenance.roots m (m (p+5)) a ∪ SignatureProvenance.roots m (m (p+6)) b) at h
    rcases Finset.mem_insert.mp h with rfl|sub
    · exact loc.1
    · rcases Finset.mem_union.mp sub with aa|bb
      · exact ha loc.2.2.2.1 j aa
      · exact hb loc.2.2.2.2 j bb
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;> simpa [cell,side,flag] using h

private theorem spelledFits {L ss : List ParseSymbol} {ids : List ℕ}
    (spelled : NumericParsePass.spells L ids ss) : ∀id∈ids,id < L.length := by
  induction spelled with
  | nil => simp
  | @cons i x is xs atX rest ih =>
    intro id mem
    rcases List.mem_cons.mp mem with rfl|sub
    · exact (List.getElem?_eq_some_iff.mp atX).1
    · exact ih id sub

private theorem rowCount (t : Table) (rs : List NumericParsePass.Item) : (namedRows t rs).length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,List.length_cons,ih]
private theorem rowIds (t : Table) (rs : List NumericParsePass.Item) :
    (namedRows t rs).map Prod.snd=(pack t rs).1 := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,pack,List.map_cons,ih]

theorem solution : NativePublishScopedQueryLayer.Spec := by
  constructor
  · intro σ w top src last f N base cursor low work journal mode arena b width side L ss S xs t old p perm temp c P η pc
      ready rs ids trace layoutGuard idFits capLimit plan safeWidthBase originalWidths symbolFit wide entry installed side' tree
    unfold code at installed
    have act := leftAt installed
    have pub := afterAt installed
    rw [native_run_query_layer_with_intermediate_frames.2] at pub
    obtain ⟨t₁,names,nodes,seen,L',time,nameCap,nodeCap,_,extended,newLen,model,spelled,spans,pc₁,measured,frame,dict,
      coins,permCache,tempCache,journalAt,logged,descriptors,bits,firstFields,lastFields,heap,ui,uo,early₁,peak₁⟩:=
      native_retain_scoped_query_layer_words σ w top src last f N base cursor low work journal mode
        arena width side L ss S xs t old p perm temp c P η pc ready layoutGuard idFits capLimit entry act
    let u:=run P η c t₁
    let s:=observe u
    let endTop:=top+names+nodes
    let q:=last-6*rs.length
    let rt:=s.mem 54
    let rowData:=row (turn mode) work arena.C rs.length rt
    let Drow:=rowAddress b.D b.row
    have capEnd : endTop ≤ min Drow b.widthBase := by
      have caps := plan.capacity side'
      change _+NativeCompiledParseEdit.allocated none 0 0 width side' (namedRows t rs) ≤ min Drow b.widthBase at caps
      change nodes ≤ NativeCompiledParseEdit.allocated none 0 0 width side' (namedRows t rs) at nodeCap
      exact (Nat.add_le_add (Nat.add_le_add_left nameCap _) nodeCap).trans caps
    have rowBound : endTop ≤ Drow := capEnd.trans (min_le_left _ _)
    have widthBound : endTop ≤ b.widthBase := capEnd.trans (min_le_right _ _)
    obtain ⟨rowFloor,rowFit,jobFit⟩:=plan.directory
    obtain ⟨big,highFit,lastFit,limitFit,workFit,compFit⟩:=plan.bindRoom
    have topFit : endTop<cap σ := by change Drow+5<cap σ at rowFit;omega
    have rootData := native_measure_sampled_query_layer_population (turn mode) arena (top+names) nodes seen width side'
      (namedRows t rs) s measured
    have rootFit : rt<cap σ := by
      change (rt=0 ∧ _) ∨ (128 ≤ rt ∧ rt+13 ≤ endTop ∧ _) at rootData
      rcases rootData with h|h <;> omega
    have namedCount := rowCount t rs
    have rootCount : (rt=0 ∧ rowData.population=0) ∨ (128 ≤ rt ∧ s.mem (rt+12)=rowData.population) := by
      change (rt=0 ∧ rs.length=0) ∨ (128 ≤ rt ∧ s.mem (rt+12)=rs.length)
      rcases rootData with ⟨zero,empty⟩|⟨low,_,size⟩
      · exact .inl ⟨zero,by rw [←namedCount,empty];rfl⟩
      · exact .inr ⟨low,size.trans namedCount⟩
    let dictPtr:=s.mem (f+4)
    have dictFit : dictPtr<cap σ := by
      cases tEq : (pack t rs).2 with
      | none =>
        rw [tEq] at dict
        change dictPtr=0 at dict
        omega
      | some tree =>
        rw [tEq] at dict
        change placed arena.B arena.R endTop s.mem dictPtr (encode tree) at dict
        unfold placed at dict
        have p := dict.2.1
        omega
    obtain ⟨fSide,fComp,fPlan⟩:=plan.headers
    have activeControls : wordsAt s.mem f [work,arena.C] := by
      intro i hi
      have ways : i=0 ∨ i=1 := by simp at hi;omega
      have h := congrArg BitVec.toNat (firstFields i (by simp at hi;omega))
      rcases ways with rfl|rfl
      · change (u.mem f).toNat=work
        exact h.trans fSide
      · change (u.mem (f+1)).toNat=arena.C
        exact h.trans fComp
    have newControls : wordsAt s.mem (f+17) [Drow,last,b.widthBase,b.nextSource,b.nextLimit] := by
      intro i hi
      exact (congrArg BitVec.toNat (lastFields _ (by omega))).trans (fPlan i hi)
    have widthImage : widthPlane b.widthBase s.mem L := by
      intro i l look
      have bound := (List.getElem?_eq_some_iff.mp look).1
      have fixed := heap (b.widthBase+i) (originalWidths i bound names nameCap nodes nodeCap)
      exact (congrArg BitVec.toNat fixed).trans (plan.widthImage i l look)
    have bLength : q+6*rs.length=last := by
      unfold q
      have h := plan.lengthFit.1
      change 6*rs.length ≤ last at h
      omega
    have newRow : ∀z∈rowData.words,z<cap σ := by
      intro z h
      have n : rs.length<cap σ := plan.lengthFit.2
      have boolFit : (if half (turn mode) then 1 else 0 : ℕ)<cap σ := by split <;> omega
      change z∈[rt,rs.length,if half (turn mode) then 1 else 0,work,arena.C] at h
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
    have readBits : ∀i∈(pack t rs).1,s.mem (work+i)=NativePatchRelay.bit side' i := by
      intro i hi
      rw [←rowIds t rs] at hi
      obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hi
      exact bits _ hr
    obtain ⟨safeRow,safeFrame,safeDst,safeWidth,widthAway,workAway⟩:=plan.separation
    have safeWidthBound : b.widthBase+L'.length ≤ f := by omega
    have widthAway' : Drow+5 ≤ b.widthBase ∨ b.widthBase+L'.length ≤ Drow := by omega
    have workAway' : Drow+5 ≤ work ∨ work+L'.length ≤ Drow := by omega
    have assemble : NativeContinueSeparatedQueryFrame.Input (cap σ) f b.D b.row last q b.widthBase b.nextSource
        b.nextLimit dictPtr rowData width side' t rs L L' (NativeInternedParsePass.symbols mode S ss) s :=
      ⟨⟨big,(by have h:=layoutGuard.arena.2.1;have z:=layoutGuard.upper.1;omega),highFit,lastFit,limitFit,dictFit⟩,
        ⟨frame,activeControls,rfl,newControls⟩,⟨rowFloor,rowFit,newRow,rfl⟩,⟨rfl,rootCount⟩,
        ⟨narrowRelay plan.relay newLen,bLength⟩,⟨safeRow,safeFrame,safeDst,safeWidthBound,widthAway',workAway'⟩,
        ⟨ready.names.1,extended,model,spelled,spans,symbolFit⟩,descriptors,widthImage,readBits⟩
    obtain ⟨v,publish,rowReady,widePlane,nextData,dictAt,r57,r58,r59,r60,r62,r63,vi,vo,heapV⟩:=
      native_publish_query_layer_across_separated_bands.1 (cap σ) f b.D b.row last q b.widthBase b.nextSource b.nextLimit dictPtr
        rowData width side' t rs L L' (NativeInternedParsePass.symbols mode S ss) s assemble
    obtain ⟨t₂,t₂Bound,pc₂,agree,early₂,peak₂⟩:=native_command_link (publishCmd (turn mode))
      (native_publish_query_layer_across_separated_bands.2 (half (turn mode))) σ w wide s v (10*rs.length+20) publish
        P η (tailAt mode pc) u pc₁ pub ⟨fun _ _=>rfl,rfl,rfl⟩
    let d:=run P η u t₂
    have runEnd : run P η c (t₁+t₂)=d := consecutive P η c t₁ t₂
    have kept (i : ℕ) (loc : Outside 64 i) (safe : NativeContinueSeparatedQueryFrame.Protected b.D b.row b.nextSource b.widthBase t rs i) :
        d.mem i=u.mem i := BitVec.eq_of_toNat_eq ((agree.mem i loc).trans (heapV i safe))
    have sideLog : trace.log.length ≤ 2*(pack t rs).1.length := by
      cases eq : mode
      · change (updates (sample mode) p perm temp η ids c.coinPos).log.length ≤ _
        simp only [eq,sample,updates,if_true]
        exact (native_compose_query_side_visits w p perm temp η c.coinPos ids).2.2.2.1
      · simp [trace,updates,sample,eq]
    have cacheGuard (i : ℕ) (safe : (p.persistentSide ≤ i ∧ i < p.persistentSide+N) ∨
        (p.persistentFlag ≤ i ∧ i < p.persistentFlag+N) ∨ (p.querySide ≤ i ∧ i < p.querySide+N) ∨
        (p.queryFlag ≤ i ∧ i < p.queryFlag+N) ∨ (journal ≤ i ∧ i < journal+2*(pack t rs).1.length) ∨ i=f+16)
        (lo : 128 ≤ i) : d.mem i=u.mem i :=
      kept i (.inr lo) (plan.cacheKept _ safe)
    have readPlane (lo i : ℕ) (h : 128 ≤ lo) (index : i<N)
        (sourcePlane : lo=p.persistentSide ∨ lo=p.persistentFlag ∨ lo=p.querySide ∨ lo=p.queryFlag) :
        d.mem (lo+i)=u.mem (lo+i) := by
      rcases sourcePlane with rfl|rfl|rfl|rfl <;> exact cacheGuard _ (by omega) (by omega)
    obtain ⟨lp,lf,lq,lqf,lj⟩:=layoutGuard.floor
    have afterZero (i : ℕ) (lo : 128 ≤ i) (hi : i<endTop) : (observe d).mem i=s.mem i := by
      have region : i<Drow := by omega
      have apart : Drow+5 ≤ b.nextSource := safeRow.trans (min_le_right _ _)
      refine congrArg BitVec.toNat (kept i (.inr lo) ⟨?_,?_,Or.inl region,.inl (by omega),?_⟩)
      · simp [NativeContinueSeparatedQueryFrame.regs];omega
      · simp [NativePatchRelay.regs];omega
      · intro _ _;omega
    have finalDict : optionPlaced arena.B arena.R endTop (observe d) 50 (pack t rs).2 := by
      have p50 : (observe d).mem 50=dictPtr := (agree.mem _ (.inl (by decide))).trans dictAt
      cases tEq : (pack t rs).2 with
      | none =>
        rw [tEq] at dict
        exact p50.trans dict
      | some tree =>
        rw [tEq] at dict
        change placed arena.B arena.R endTop s.mem dictPtr (encode tree) at dict
        obtain ⟨true_,_⟩:=native_preserve_signature_heap_frame arena.B arena.R endTop 128 arena.B endTop dictPtr s (observe d)
          (encode tree) dict le_rfl le_rfl (rootFloor _ dict) afterZero
        change placed arena.B arena.R endTop (observe d).mem ((observe d).mem 50) (encode tree)
        rwa [p50]
    have topWord : (d.mem 6).toNat=endTop := (congrArg BitVec.toNat (kept 6 (.inl (by decide))
      ⟨by decide,by decide,.inl (by change 6<Drow;omega),.inl (by have := plan.relay.targetLo;omega),
        fun _ _=>by have := plan.relay.widthLo;omega⟩)).trans measured.1
    have caller (i : ℕ) (hi : f+22 ≤ i) : d.mem i=c.mem i := by
      have rowBelow : Drow+5 ≤ f := safeFrame
      have dstBelow : b.nextSource+3*rs.length ≤ f := safeDst
      have fFloor : 128 ≤ f := assemble.room.2.1
      have safe : NativeContinueSeparatedQueryFrame.Protected b.D b.row b.nextSource b.widthBase t rs i := by
        refine ⟨?_,?_,.inr (by omega),.inr (by omega),?_⟩
        · simp [NativeContinueSeparatedQueryFrame.regs];omega
        · simp [NativePatchRelay.regs];omega
        · intro id mem
          have within : id < L'.length := spelledFits spelled id mem
          omega
      exact (kept i (.inr (by omega)) safe).trans (lastFields i (by omega))
    have beforeRun : ∀i< t₁+t₂,¬IsCompleted P (run P η c i) := by
      intro i h
      by_cases earlier : i<t₁
      · exact early₁ _ earlier
      · rw [show i=t₁+(i-t₁) by omega,consecutive];exact (early₂ _ (by omega)).2.2
    have peak : ∀i ≤ t₁+t₂,usedCells (run P η c i) ≤ usedCells c+(t₁+t₂ : ℕ) := by
      intro i h
      by_cases earlier : i ≤ t₁
      · exact (peak₁ _ earlier).trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by omega)) _)
      · rw [show i=t₁+(i-t₁) by omega,consecutive]
        have q := (peak₂ (i-t₁) (by omega)).2
        calc
          _ ≤ usedCells u+(i-t₁ : ℕ) := q
          _ ≤ (usedCells c+(t₁ : ℕ))+(t₂ : ℕ) :=
            add_le_add (peak₁ _ le_rfl) (ENat.natCast_le_natCast.mpr (by omega))
          _ = _ := by rw [ENat.natCast_add,add_assoc]
    have r54Keeps : (observe d).mem 54=(observe u).mem 54 := by
      exact congrArg BitVec.toNat (kept 54 (.inl (by decide))
        ⟨by decide,by decide,.inl (by change 54<Drow;omega),.inl (by have := plan.relay.targetLo;omega),
        fun _ _=>by have := plan.relay.widthLo;omega⟩)
    have measuredAfter : NativeMeasuredSplice.Result (turn mode) arena (top+names) nodes tree seen (observe d) := by
      refine native_transport_measured_tree_result _ _ _ _ _ _ _ _ layoutGuard.arena.1 ?_ measured
        (topWord.trans measured.1.symm) r54Keeps ?_
      · exact (Nat.add_le_add (Nat.add_le_add_left nameCap _) nodeCap).trans (capLimit side')
      · intro i lo bound
        refine congrArg BitVec.toNat (kept i (.inr lo) ⟨?_,?_,.inl (by omega),.inl (by omega),?_⟩)
        · simp [NativeContinueSeparatedQueryFrame.regs];omega
        · simp [NativePatchRelay.regs];omega
        · intro _ _;omega
    refine ⟨t₁+t₂,names,nodes,rt,seen,L',Nat.add_le_add time t₂Bound,extended,newLen,model,spelled,?_,?_,?_,?_,?_,?_,?_,?_,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,beforeRun,peak⟩
    · exact runEnd ▸ pc₂
    · exact runEnd ▸ ((peak₂ _ le_rfl).1.trans coins)
    · exact runEnd ▸ measuredAfter
    · exact runEnd ▸ r54Keeps
    · rw [runEnd]
      intro i h
      exact copyCell (perm i) (readPlane _ _ lp h (.inl rfl)) (readPlane _ _ lf h (.inr (.inl rfl))) (permCache i h)
    · rw [runEnd]
      intro i h
      exact copyCell (trace.cache i) (readPlane _ _ lq h (.inr (.inr (.inl rfl)))) (readPlane _ _ lqf h (.inr (.inr (.inr rfl))))
        (tempCache i h)
    · rw [runEnd]
      have frameLo : 128 ≤ f := by have a := layoutGuard.arena.2.1;have h := layoutGuard.upper.1;omega
      exact (congrArg BitVec.toNat (cacheGuard _ (by omega) (by omega))).trans journalAt
    · rw [runEnd]
      intro i h
      have n : i<trace.log.length := h
      exact (congrArg BitVec.toNat (cacheGuard (journal+i) (by omega) (by omega))).trans (logged i h)
    · rw [runEnd]
      intro i
      exact (agree.mem _ (.inr (by change 128 ≤ Drow at rowFloor;omega))).trans (rowReady i)
    · exact runEnd ▸ ((agree.mem _ (.inl (by decide))).trans r62)
    · exact runEnd ▸ ((agree.mem _ (.inl (by decide))).trans r63)
    · exact runEnd ▸ topWord
    · exact runEnd ▸ finalDict
    · rw [runEnd]
      intro i h
      exact (agree.mem _ (.inr (by have := plan.relay.targetLo;omega))).trans (nextData i h)
    · rw [runEnd]
      intro i x h
      exact (agree.mem _ (.inr (by have := plan.relay.widthLo;omega))).trans (widePlane i x h)
    · exact runEnd ▸ ((agree.mem _ (.inl (by decide))).trans r57)
    · exact runEnd ▸ ((agree.mem _ (.inl (by decide))).trans r58)
    · exact runEnd ▸ ((agree.mem _ (.inl (by decide))).trans r59)
    · exact runEnd ▸ ((agree.mem _ (.inl (by decide))).trans r60)
    · exact runEnd ▸ caller
    · rw [runEnd]
      intro i known
      exact (kept i known.1.1.1 known.2).trans (heap i known.1)
    · exact runEnd ▸ (agree.input.trans (vi.trans ui))
    · exact runEnd ▸ (agree.output.trans (vo.trans uo))
  · intro mode pc
    unfold code endAt tailAt
    rw [List.length_append,blen,←Nat.add_assoc,native_run_query_layer_with_intermediate_frames.2]
