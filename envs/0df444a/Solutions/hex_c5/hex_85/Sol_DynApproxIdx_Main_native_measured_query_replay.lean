-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_query_replay
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-17T21:57:37.135858+00:00
-- url     : https://prove2.me/submissions/61b467a2-38ea-408d-a0a9-2fdb775f4936

import Definitions.hex_0a.hex_8a.Def_DynApproxIdx_Main_NativeMeasuredQueryReplay
import Theorems.hex_84.hex_5c.Thm_DynApproxIdx_Main_native_copy_raw_pattern_on_late_rejection
import Theorems.hex_d6.hex_e2.Thm_DynApproxIdx_Main_native_seal_query_parse_and_record_rejection
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_3d.hex_a6.Thm_DynApproxIdx_Main_native_run_exact_fallback_on_retained_pattern
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeMeasuredQueryReplay (Replay)
open DynApproxIdx.Main.NativePermanentEditLayout (inverse start)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern scratch)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.TemporarySideJournal (observe)
open DynApproxIdx.Main.NativeLetterIngress (rootAt inverseAt)
set_option maxHeartbeats 2600000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem observed {w : ℕ} (c : Config w) : Matches (observe c) (view c) :=
  ⟨fun _ _=>rfl,rfl,rfl⟩

section
open DynApproxIdx.Main.NativeFinishParsedQuery
private theorem prepared :
  ∀ (σ w U H B top root row pop k pc : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (pat text : List ℕ) (κ : QKind) (P : Program) (η : ℕ → BitVec w) (c : Config w) (fast : ℕ → Program),
    NativeFinishPreparedQuery.Input (cap σ) U H B top root row pop k x names pat text κ (TemporarySideJournal.observe c) →
    0 < w → 8*(sealCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*((NativeFallbackGate.loadFlag flagCell).degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(NativeRunStoredFallback.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    c.pc=pc → At P pc (code pc fast) →
    ∃ (cost : ℕ),cost ≤ controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+
      NativeSnapshotFallback.snapshotTime x text.length+(NativeRawSearch.program.emit.size+2)*NativeRawSearch.work pat.length text.length k κ else 0) ∧
      let d:=run P η c cost
      Outcome pc k fast pop pat text κ c d ∧ d.input=c.input ∧
      (1 < pop → Replay U H root (observe c) (observe d)) ∧
      (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,(run P η c j).coinPos=c.coinPos ∧
        usedCells (run P η c j)≤usedCells c+(controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+
          NativeSnapshotFallback.snapshotTime x text.length+136 else 0) : ℕ) := by
  intro σ w U H B top root row pop k pc x names pat text κ P η c fast ready width wide gateWide searchWide entry here
  let R:=cap σ
  let s:=observe c
  let bad : Bool:=decide (1 < pop)
  unfold NativeFinishParsedQuery.code at here
  simp only [List.append_assoc] at here
  have firstAt := leftAt here
  have tailAt := afterAt here
  rw [blen] at tailAt
  change At P (routeAt pc) _ at tailAt
  have gateAt := leftAt tailAt
  have afterGate := afterAt tailAt
  have sizeGate : routeAt pc+(NativeFallbackGate.code flagCell (routeAt pc) (lateAt pc fast)).length=goodAt pc := by
    simp [goodAt,NativeFallbackGate.accepted,NativeFallbackGate.code,NativeFallbackGate.branchCode,blen,Nat.add_assoc]
  rw [sizeGate] at afterGate
  have lateCode := afterAt afterGate
  change At P (lateAt pc fast) _ at lateCode
  obtain ⟨a,u,aBound,terminal,flag,frame,success,ui,uo,heapU⟩:=native_seal_query_parse_and_record_rejection.1
    R U H root row pop pat.length (2+κ.code) text.length k s ready.sealReady
  obtain ⟨t,tBound,pc₁,rel,early₁,peak₁⟩:=native_command_link sealCmd native_seal_query_parse_and_record_rejection.2
    σ w wide s u a terminal P η pc c entry firstAt (observed c)
  let c₁:=run P η c t
  have flagFit : flagCell<R := by obtain ⟨low,_,_,_,_⟩:=ready.sealReady.room;change 140<R;omega
  have actualFlag : u.mem flagCell=(if bad then 1 else 0) := by
    by_cases h : 1 < pop <;> simpa [bad,h] using flag
  obtain ⟨v,vBound,pc₂,vi,vo,heap₂,early₂,peak₂⟩:=native_select_rejected_query_path σ w flagCell (routeAt pc) (lateAt pc fast)
    bad P η c₁ u (by decide) flagFit width gateWide pc₁ gateAt rel actualFlag
  let c₂:=run P η c₁ v
  have endPrefix : run P η c (t+v)=c₂ := consecutive P η c t v
  have pBudget : t+v ≤ controlTime := by
    unfold controlTime
    have mul := Nat.mul_le_mul_left (sealCmd.emit.size+2) aBound
    exact Nat.add_le_add (tBound.trans mul) vBound
  have prefixInput : c₂.input=c.input := vi.trans (rel.input.trans ui)
  have prefixOutput : c₂.output=c.output := vo.trans (rel.output.trans uo)
  have earlyPrefix (j : ℕ) (jLo : j<t+v) : ¬IsCompleted P (run P η c j) := by
    by_cases old : j<t
    · exact (early₁ j old).2.2
    · rw [show j=t+(j-t) by omega,consecutive];exact early₂ _ (by omega)
  have peakPrefix (j : ℕ) (jLo : j ≤ t+v) :
      (run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j) ≤ usedCells c+(controlTime : ℕ) := by
    by_cases old : j ≤ t
    · exact ⟨(peak₁ j old).1,(peak₁ j old).2.trans (add_le_add_right
        (ENat.natCast_le_natCast.mpr (by omega : j ≤ controlTime)) _)⟩
    · rw [show j=t+(j-t) by omega,consecutive]
      have h := peak₂ _ (by omega : j-t ≤ v)
      refine ⟨h.1.trans (peak₁ _ le_rfl).1,h.2.trans ?_⟩
      have q : t+NativeFallbackGate.allowance flagCell ≤ controlTime := by
        unfold controlTime
        have mul:=Nat.mul_le_mul_left (sealCmd.emit.size+2) aBound
        exact Nat.add_le_add_right (tBound.trans mul) _
      calc
        _ ≤ (usedCells c+(t : ℕ))+(NativeFallbackGate.allowance flagCell : ℕ) := add_le_add_left (peak₁ t le_rfl).2 _
        _ = usedCells c+(t+NativeFallbackGate.allowance flagCell : ℕ) := by rw [ENat.natCast_add,add_assoc]
        _ ≤ _ := add_le_add_right (ENat.natCast_le_natCast.mpr q) _
  by_cases reject : 1 < pop
  · let inv:=inverse U H
    let d:=observe c₂
    have rejectedAt : c₂.pc=lateAt pc fast := by simpa [bad,reject] using pc₂
    have keepState (j : ℕ) (loc : Outside 64 j) (p : j≠7) (q : j≠8) : d.mem j=u.mem j :=
      (congrArg BitVec.toNat (heap₂ j loc p q)).trans (rel.mem j loc)
    have persistent (j : ℕ) (hi : 149 ≤ j) : d.mem j=s.mem j :=
      (keepState j (.inr (by omega)) (by omega) (by omega)).trans
        (heapU j (by omega) (by change j≠140;omega) (.inr (.inr (by change 149 ≤ j;omega))))
    have invLow : 149 ≤ inv := by
      have bound := ready.sealReady.scale
      have h : 96*U ≤ start U H := Nat.mul_le_mul_right _ (by omega)
      unfold inv inverse
      omega
    obtain ⟨config,mAt,kindAt,nAt,kAt⟩:=frame reject
    have fixedConfig : wordsAt d.mem base (NativeEnterRejectedMode.config U inv root) := by
      intro i hi
      have g : 128 ≤ base+i := by change 128 ≤ 141+i;omega
      rw [keepState _ (.inr g) (by omega) (by omega)]
      exact config i hi
    have liveTree : rootAt B R top d root x ∧ NativeLetterIngress.highAt d root x := by
      cases x with
      | none => exact ⟨ready.tree,ready.treeHigh⟩
      | some x =>
        obtain ⟨tree,roots⟩:=native_preserve_signature_heap_frame B R top 161 B top root s d x ready.tree le_rfl le_rfl ready.treeHigh
          (fun j low _=>persistent j (by omega))
        refine ⟨tree,?_⟩
        change ∀j∈SignatureProvenance.roots d.mem root x,161 ≤ j
        rw [roots]
        exact ready.treeHigh
    obtain ⟨smaller,lex,patFit,textFit⟩:=ready.bounds
    have fallback : NativeRunStoredFallback.Input R U B top inv root k x names pat text κ d := by
      refine ⟨⟨⟨ready.sealReady.scale,by omega,smaller,lex,patFit,textFit,ready.sealReady.regions.2⟩,
        ⟨ready.sealReady.room.2.2.2.2,ready.sealReady.queries.2.2.2,ready.paths⟩,fixedConfig,liveTree.1,liveTree.2,
        ready.spelling,?_,ready.rawWords,?_,rfl⟩,?_⟩
      · intro i l look
        exact (persistent _ (by omega)).trans (ready.vocabulary i l look)
      · exact ⟨(keepState _ (.inl (by decide)) (by decide) (by decide)).trans mAt,
          (keepState _ (.inl (by decide)) (by decide) (by decide)).trans kindAt,
          (keepState _ (.inl (by decide)) (by decide) (by decide)).trans nAt,
          (keepState _ (.inl (by decide)) (by decide) (by decide)).trans kAt⟩
      · intro i hi
        exact (persistent _ (by unfold pattern;omega)).trans (ready.retained reject i hi)
    obtain ⟨cost,out,costB,correct,leave,inp,opt,heap,early₃,peak₃⟩:=
      native_run_exact_fallback_on_retained_pattern σ w U B top inv root k x names pat text κ d fallback searchWide
        P η (lateAt pc fast) c₂ rejectedAt lateCode (observed c₂)
    have final : run P η c ((t+v)+cost)=run P η c₂ cost := by rw [consecutive,endPrefix]
    refine ⟨(t+v)+cost,?_,?_,?_,?_,?_,?_⟩
    · rw [if_pos reject]
      exact Nat.add_le_add pBudget costB
    · rw [final,Outcome,if_pos reject]
      exact ⟨leave,out,opt.trans (congrArg (·++out) prefixOutput),correct⟩
    · rw [final]
      exact inp.trans prefixInput
    · intro _
      rw [final]
      have steady (j : ℕ) (lo : 128 ≤ j) (hi : j < pattern U inv) :
          (observe (run P η c₂ cost)).mem j=u.mem j := by
        have before : j < NativeEnterRejectedMode.snapshot U inv := by
          unfold pattern at hi
          unfold NativeEnterRejectedMode.snapshot
          omega
        have away : j∉NativeRawSearchSpace.workspace (scratch U inv) := by
          unfold pattern at hi
          simp only [NativeRawSearchSpace.workspace,scratch,Finset.mem_Ico]
          omega
        exact (congrArg BitVec.toNat (heap _ lo (.inl before) away)).trans
          (keepState j (.inr lo) (by omega) (by omega))
      refine ⟨(steady flagCell (by decide)
        (by change 140 < pattern U inv;unfold pattern;omega)).trans (by simpa [reject] using flag),?_,?_⟩
      · intro j hj
        have bound : j<8 := hj
        exact (steady (base+j) (by change 128 ≤ 141+j;omega)
          (by change 141+j < pattern U inv;unfold pattern;omega)).trans (config j hj)
      · intro j lo hi different safe
        exact (steady j lo hi).trans (heapU j lo different (.inr safe))
    · intro j small
      by_cases old : j<t+v
      · exact earlyPrefix j old
      · rw [show j=(t+v)+(j-(t+v)) by omega,consecutive,endPrefix]
        exact early₃ _ (by omega)
    · intro j small
      rw [if_pos reject]
      by_cases old : j ≤ t+v
      · obtain ⟨coin,peak⟩:=peakPrefix j old
        exact ⟨coin,peak.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by omega)) _)⟩
      · rw [show j=(t+v)+(j-(t+v)) by omega,consecutive,endPrefix]
        obtain ⟨coin,peak⟩:=peak₃ _ (by omega : j-(t+v) ≤ cost)
        have before := peakPrefix (t+v) le_rfl
        rw [endPrefix] at before
        refine ⟨coin.trans before.1,peak.trans ?_⟩
        calc
          _ ≤ (usedCells c+(controlTime : ℕ))+(NativeRunStoredFallback.entryTime+NativeSnapshotFallback.snapshotTime x text.length+136 : ℕ) :=
            add_le_add_left before.2 _
          _ = _ := by simp only [ENat.natCast_add,add_assoc]
  · have good : c₂.pc=goodAt pc := by simpa [bad,reject,goodAt] using pc₂
    refine ⟨t+v,by simpa [reject] using pBudget,?_,endPrefix ▸ prefixInput,fun h=>(reject h).elim,earlyPrefix,?_⟩
    · rw [Outcome,if_neg reject,endPrefix]
      refine ⟨good,prefixOutput,?_⟩
      intro i loc keep
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at keep
      exact (heap₂ i loc keep.1 keep.2.1).trans (BitVec.eq_of_toNat_eq
        ((rel.mem i loc).trans (success (by omega) i keep.2.2)))
    · intro j small
      simpa [reject] using peakPrefix j small
end

open DynApproxIdx.Main.NativeFinishEnteredQuery
open DynApproxIdx.Main.NativeFinishParsedQuery (Outcome controlTime sealCmd)
open DynApproxIdx.Main.NativeLetterIngress (highAt)
open DynApproxIdx.Main.FixedScaleController (header directory)
open DynApproxIdx.Main.NativeSnapshotFallback (snapshotTime)
set_option maxHeartbeats 3200000

theorem solution : NativeMeasuredQueryReplay.Spec := by
  intro σ w U H B top root row pop k pc x names pat text κ P η c fast plain width copyWidth sealWidth routerWidth
    fallbackWidth pcAt placed
  let R:=cap σ
  let s:=observe c
  let entry:=routeAt pc
  let f:=FixedScaleQueryArena.frame U H
  let O:=NativeRetainIngressPattern.stored U H
  let V:=FixedScaleQueryArena.limit U H
  have scale := plain.finish.sealReady.scale
  have region := plain.copy.region
  have floor : 256 ≤ O := by unfold O NativeRetainIngressPattern.stored pattern;omega
  have inverseLow : 149 ≤ inverse U H := by unfold inverse NativePermanentEditLayout.start;omega
  have fBig : inverse U H+U < f := by unfold f FixedScaleQueryArena.frame FixedScaleQueryArena.limit;omega
  change O<f at fBig
  obtain ⟨minimum,rowFloor,rowFit,popFit,rootFit⟩:=plain.finish.sealReady.room
  obtain ⟨rowAt,popAt⟩:=plain.finish.sealReady.top
  obtain ⟨ticks,u,copyTimeBound,copyTrace,retained,uRow,uFrame,ui,uo,small,unchanged⟩:=
    native_copy_raw_pattern_on_late_rejection.1 R U H row pop pat s plain.copy rowFloor rowFit popFit rowAt popAt
  have headAt := leftAt placed
  have tailAt := afterAt placed
  rw [blen] at tailAt
  obtain ⟨steps,frontBound,entered,rel,early,peak⟩:=native_command_link load native_copy_raw_pattern_on_late_rejection.2
    σ w copyWidth s u ticks copyTrace P η pc c pcAt headAt (observed c)
  let c₁:=run P η c steps
  let v:=observe c₁
  have high (i : ℕ) (lo : 128 ≤ i) (apart : i < O ∨ O+pat.length ≤ i) (spill : i≠f+31) : v.mem i=s.mem i :=
    (rel.mem i (.inr lo)).trans (unchanged i (by simp [NativeCopyLateQueryPattern.modified];omega) spill apart)
  have past (i : ℕ) (lo : 128 ≤ i) (hi : i<O) : v.mem i=s.mem i := high i lo (.inl hi) (by omega)
  have ready : NativeFinishPreparedQuery.Input R U H B top root row pop k x names pat text κ v := by
    obtain ⟨fits,boundNames,boundPat,boundText⟩:=plain.finish.bounds
    have sealed : NativeSealQueryParse.Input R U H root row pop pat.length (2+κ.code) text.length k v := by
      obtain ⟨atH,atU,atRoot,atFlag⟩:=plain.finish.sealReady.fields
      obtain ⟨atM,atTag,atN,atK⟩:=plain.finish.sealReady.saved
      refine ⟨scale,plain.finish.sealReady.room,plain.finish.sealReady.queries,?_,?_,?_,plain.finish.sealReady.regions⟩
      · exact ⟨(past (header+5) (by decide) (by change 133<O;omega)).trans atH,
          (past (header+7) (by decide) (by change 135<O;omega)).trans atU,
          (past directory (by decide) (by change 160<O;omega)).trans atRoot,
          (past flagCell (by decide) (by change 140<O;omega)).trans atFlag⟩
      · exact ⟨(rel.mem 62 (.inl (by decide))).trans uRow,
          (high _ (by omega) plain.rowAway plain.frameAway).trans popAt⟩
      · exact ⟨(past 155 (by decide) (by omega)).trans atM,(past 156 (by decide) (by omega)).trans atTag,
          (past 131 (by decide) (by omega)).trans atN,(past 128 (by decide) (by omega)).trans atK⟩
    have inv : NativeLetterIngress.inverseAt (inverse U H) v.mem names := by
      intro i l look
      have idx := (List.getElem?_eq_some_iff.mp look).1
      have here : inverse U H+i<O := by unfold O NativeRetainIngressPattern.stored pattern;omega
      exact (past _ (by omega) here).trans (plain.finish.vocabulary i l look)
    have tree : rootAt B R top v root x ∧ highAt v root x := by
      cases x with
      | none=>exact ⟨plain.finish.tree,plain.finish.treeHigh⟩
      | some x =>
        obtain ⟨tree,roots⟩:=native_preserve_signature_heap_frame B R top 161 B top root s v x
          plain.finish.tree le_rfl le_rfl plain.finish.treeHigh (fun j lo topJ=>past j (by omega) (by unfold O NativeRetainIngressPattern.stored pattern;omega))
        refine ⟨tree,?_⟩
        change ∀j∈SignatureProvenance.roots v.mem root x,161 ≤ j
        rw [roots]
        exact plain.finish.treeHigh
    refine ⟨⟨sealed,plain.finish.bounds,plain.finish.paths,tree.1,tree.2,plain.finish.spelling,inv,plain.finish.rawWords⟩,?_⟩
    intro rejected i hi
    have addr : 128 ≤ O+i := by omega
    exact (rel.mem _ (.inr addr)).trans (retained rejected i hi)
  obtain ⟨more,restBound,effect,inputEnd,replay,earlyRest,peakRest⟩:=
    prepared σ w U H B top root row pop k entry x names pat text κ P η c₁ fast
      ready width sealWidth routerWidth fallbackWidth entered tailAt
  have copyB : steps≤ copyTime pop pat.length := frontBound.trans (Nat.mul_le_mul_left _ copyTimeBound)
  have final : run P η c (steps+more)=run P η c₁ more := consecutive P η c steps more
  have c₁in : c₁.input=c.input := rel.input.trans ui
  have c₁out : c₁.output=c.output := rel.output.trans uo
  have coins : c₁.coinPos=c.coinPos := (peak steps le_rfl).1
  refine ⟨steps+more,?_,?_,final ▸ (inputEnd.trans c₁in),?_,?_,?_⟩
  · omega
  · rw [final,Outcome]
    unfold Outcome at effect
    split
    · rename_i chosen
      rw [if_pos chosen] at effect
      obtain ⟨done,out,output,correct⟩:=effect
      exact ⟨done,out,output.trans (congrArg (·++out) c₁out),correct⟩
    · rename_i chosen
      rw [if_neg chosen] at effect
      obtain ⟨done,output,keep⟩:=effect
      refine ⟨done,output.trans c₁out,?_⟩
      intro j outside miss
      have n38 : j≠38 := by intro h;subst j;exact miss (by simp)
      exact (keep j outside miss).trans (BitVec.eq_of_toNat_eq
        ((rel.mem j outside).trans (small j n38 (by omega))))
  · intro late
    rw [final]
    have state:=replay late
    refine ⟨state.sticky,state.frame,?_⟩
    intro j low upper different away
    exact (state.permanent j low upper different away).trans (past j low upper)
  · intro j before
    by_cases earlier : j< steps
    · exact (early j earlier).2.2
    · rw [show j=steps+(j-steps) by omega,consecutive];exact earlyRest _ (by omega)
  · intro j bound
    let extra:=controlTime+(if 1 < pop then NativeRunStoredFallback.entryTime+snapshotTime x text.length+136 else 0)
    by_cases earlier : j≤ steps
    · have before : j ≤ copyTime pop pat.length+extra := by omega
      refine ⟨(peak j earlier).1,(peak j earlier).2.trans ?_⟩
      have h := add_le_add_right (ENat.natCast_le_natCast.mpr before) (usedCells c)
      simpa only [extra,Nat.add_assoc] using h
    · rw [show j=steps+(j-steps) by omega,consecutive]
      have h := peakRest (j-steps) (by omega)
      refine ⟨h.1.trans coins,h.2.trans ?_⟩
      calc
        _ ≤ (usedCells c+(steps : ℕ))+(extra : ℕ) := add_le_add_left (peak steps le_rfl).2 _
        _ ≤ (usedCells c+(copyTime pop pat.length : ℕ))+(extra : ℕ) :=
          add_le_add_left (add_le_add_right (ENat.natCast_le_natCast.mpr copyB) _) _
        _ = _ := by
          simp [extra,add_assoc]
