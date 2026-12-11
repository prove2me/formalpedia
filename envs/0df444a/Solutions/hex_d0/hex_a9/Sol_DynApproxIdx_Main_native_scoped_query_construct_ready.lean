-- Prove2me | solution 1 for DynApproxIdx.Main.native_scoped_query_construct_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:06:17.012971+00:00
-- url     : https://prove2.me/submissions/7d4e4c71-8a62-4c2c-8c2b-828a640b4c09

import Definitions.hex_92.hex_30.Def_DynApproxIdx_Main_NativeScopedConstructReady
import Theorems.hex_72.hex_06.Thm_DynApproxIdx_Main_native_preserve_partitioned_query_dictionary_scope
import Theorems.hex_63.hex_b4.Thm_DynApproxIdx_Main_native_transport_query_measured_health
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeScopedConstructReady
open DynApproxIdx.Main.NativeRunFramedQueryLayer (InternKept BridgeKept sample)
open DynApproxIdx.Main.NativeMaterializeLayerSide (Unchanged updates)
open DynApproxIdx.Main.NativeInternedParsePass (After)
open DynApproxIdx.Main.NativeNumericBatch (named wordCharge)
open DynApproxIdx.Main.NativeReplacementTree (namedRows)
open DynApproxIdx.Main.NativeNumericFormation (items wordsAt)
open DynApproxIdx.Main.NumericParsePass (pack Item)
open DynApproxIdx.Main.OrderedNameTable (Table count)
open DynApproxIdx.Main.SignatureArena (observe)
set_option maxHeartbeats 3200000

private theorem keptRegister (j : ℕ) (lo : 128 ≤ j) : j∉NativeInternedParsePass.registers := by
  simp [NativeInternedParsePass.registers,NativeNumericBatch.fillRegs,SignatureArena.internRegs,
    SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs]
  omega
private theorem rowCount (t : Table) (rs : List Item) : (namedRows t rs).length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,List.length_cons,ih]
private theorem rowIds (t : Table) (rs : List Item) :
    (namedRows t rs).map Prod.snd=(pack t rs).1 := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,pack,List.map_cons,ih]
private theorem bufferNamed (width : ℕ→ℕ) (t : Table) (rs : List Item) :
    NativeReplacementTree.buffer width (namedRows t rs)=named width t rs := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp [NativeReplacementTree.buffer,namedRows,named,NativeReplacementTree.rowWords] at ih ⊢;rw [ih]
private theorem wordsMove {m n : ℕ→ℕ} {a : ℕ} {l : List ℕ} (h : wordsAt m a l)
    (same : ∀i<l.length,n (a+i)=m (a+i)) : wordsAt n a l := fun i hi => (same i hi).trans (h i hi)

private theorem recordLength (width : ℕ→ℕ) (t : Table) (rs : List Item) :
    (named width t rs).length=6*rs.length := by
  have filledLen (x : Item) (id : ℕ) : (NativeNumericBatch.filled width x id).length=6 := by
    cases x with
    | keep id => rfl
    | make key => cases key <;> rfl
  induction rs generalizing t with
  | nil=>rfl
  | cons h rs ih=>
    simp only [named,List.length_append,filledLen,List.length_cons,ih]
    omega

theorem solution : NativeScopedConstructReady.Spec := by
  intro σ w top last f N cursor low high journal perm trans mode a width side L ss S xs t old p perm₀ temp η c
    facts u g v used L' rs ids trace nextSide after usedLe coinU internKept _ _ _ _ _ origin sampleImg v63 v61 v59
    bits bridgeKept
  obtain ⟨aR,enough,permLo,permTrans,transTop⟩:=facts.arena
  obtain ⟨hJobs,hHigh,lastBig,lastF,fCap⟩:=facts.buffer
  obtain ⟨cLo,cHi,lLo,lHi,jLo,jHi,qsLo,qsHi,qfLo,qfHi⟩:=facts.sampler
  have hn : ids.length=(pack t (items mode side xs)).1.length := rfl
  have hr : rs.length=(items mode side xs).length := rfl
  obtain ⟨rowsFit,heightFit,shapeSide⟩:=facts.shape
  have capUsed : top+used+NativeCompiledParseEdit.allocated none 0 0 width nextSide (namedRows t rs) ≤ a.limit :=
    le_trans (Nat.add_le_add_right (Nat.add_le_add_left usedLe _) _) (facts.capacity nextSide)
  have topUsed : top+used ≤ a.limit := le_trans (Nat.le_add_right _ _) capUsed
  have limitR := enough.2.2.2.2.1
  obtain ⟨u6,u59,u61,dictU,wordsU⟩:=after
  set q:=(u.mem 61).toNat with hq
  change q+6*rs.length=last at u61
  have qLast : q ≤ last := by omega
  -- the sampler log stays in the temporary cache planes
  have bounds : ∀ j∈ids,j<N := facts.ids
  have logFacts : trace.log.length ≤ 2*ids.length ∧ ∀i∈trace.log,∃j<N,i=p.querySide+j ∨ i=p.queryFlag+j := by
    cases m : mode with
    | runs =>
      have fs:=native_compose_query_side_visits w p perm₀ temp η u.coinPos ids
      simp only [trace,updates,m,sample,if_true]
      exact ⟨fs.2.2.2.1,fun i hi=>by
        obtain ⟨j,hj,h⟩:=fs.2.2.2.2 i hi
        exact ⟨j,bounds _ hj,h⟩⟩
    | pairs => simp [trace,updates,m,sample]
  unfold NativeMaterializeLayerSide.SampleImage at sampleImg
  obtain ⟨_,_,_,_,_,_,_,savedEq,_,_,keepG⟩:=sampleImg
  -- every heap cell outside the sampler gap and the side plane survives from u to v
  have uv (i : ℕ) (lo : 128 ≤ i) (gap : i < perm ∨ trans ≤ i) (br : i < high ∨ high+N ≤ i) (fr : i < f+6) :
      v.mem i=u.mem i := by
    have unchanged : Unchanged f cursor low journal ids trace i := by
      refine ⟨lo,?_,?_,?_,?_,.inl fr,by omega⟩
      · rcases gap with h|h <;> omega
      · intro j hj;have := bounds j hj;rcases gap with h|h <;> omega
      · rcases gap with h|h <;> [exact .inl (by omega);exact .inr (by have := logFacts.1;omega)]
      · intro touched
        obtain ⟨j,small,y|y⟩:=logFacts.2 i touched <;> rcases gap with h|h <;> omega
    refine (bridgeKept i ⟨.inr lo,by simp [NativeBridgeQuerySidePlane.regs];omega,?_⟩).trans (keepG i unchanged)
    intro j hj;have := bounds j hj;omega
  have cu (i : ℕ) (lo : 128 ≤ i) (below : i < top ∨ top+used ≤ i) (buf : i < q ∨ last ≤ i) : u.mem i=c.mem i :=
    internKept i ⟨.inr lo,keptRegister i lo,below,buf⟩
  have q128 : a.jobs+a.limit ≤ q := by omega
  have v50 : (v.mem 50).toNat=(u.mem 50).toNat := by
    rw [bridgeKept 50 ⟨.inl (by omega),by simp [NativeBridgeQuerySidePlane.regs],fun j _=>by omega⟩]
    have := congrArg (fun l=>l[3]!) savedEq
    simpa [NativeQuerySideControl.saved,observe,TemporarySideJournal.observe] using this
  have v6 : (v.mem 6).toNat=(u.mem 6).toNat := by
    rw [bridgeKept 6 ⟨.inl (by omega),by simp [NativeBridgeQuerySidePlane.regs],fun j _=>by omega⟩]
    have := congrArg (fun l=>l[2]!) savedEq
    simpa [NativeQuerySideControl.saved,observe,TemporarySideJournal.observe] using this
  -- the dictionary is scoped in u, then transported to v
  have scopeU : NativeQueryDictionaryScope.Image perm trans (observe u) 50 (pack t rs).2 :=
    native_preserve_partitioned_query_dictionary_scope.2.1 perm trans top 50 50 t (pack t rs).2 (observe c) (observe u)
      transTop facts.scope origin
  have dictV := native_preserve_partitioned_query_dictionary_scope.1 perm trans a.B (cap σ) (top+used) 50 50
    (pack t rs).2 (observe u) (observe v) dictU scopeU (by simpa [observe] using v50) (by
      intro i lo h
      simp only [observe]
      rw [uv i lo (by omega) (by omega) (by omega)])
  have frameV : wordsAt (observe v).mem f [high,a.C,a.heightBound,a.jobs] := by
    refine wordsMove facts.header fun i hi => ?_
    simp only [List.length_cons,List.length_nil] at hi
    simp only [observe]
    rw [uv (f+i) (by omega) (.inr (by omega)) (.inr (by omega)) (by omega),
      cu (f+i) (by omega) (.inr (by omega)) (.inr (by omega))]
  refine ⟨⟨aR,dictV.1⟩,⟨by omega,by omega,by omega,by omega,by omega⟩,⟨v63,v61,v59⟩,⟨by omega,by omega⟩,
    frameV,facts.values,?_⟩
  intro v' c' bind match_
  have cv (i : ℕ) (h : Outside 64 i) : (observe c').mem i=v'.mem i := by
    simpa [observe,view] using match_.mem i h
  have cc (j : ℕ) (lo : 128 ≤ j) (gap : trans ≤ j) (hi : j < high) (nq : j < q) (tp : j < top ∨ top+used ≤ j) :
      (observe c').mem j=(observe c).mem j := by
    rw [cv j (.inr lo),bind.frameWords j lo (by omega)]
    simp only [observe]
    rw [uv j lo (.inr gap) (.inl hi) (by omega),cu j lo tp (.inl nq)]
  have baseDef (p' : ℕ) : MeasuredSpliceCompanion.base a.C p'=a.C+32*p' := rfl
  have enoughFacts := enough
  unfold NativeMeasuredSplice.Enough at enoughFacts
  rw [baseDef] at enoughFacts
  have healthy := native_transport_query_measured_health (NativeRunAndPublishQueryLayer.turn mode) a trans top (top+used)
    old (observe c) (observe c') facts.health (by omega) (by omega) facts.records
    (fun j lo hi => cc j (by omega) lo (by omega) (by omega) (.inl hi))
    (fun p' hp j hj => by rw [baseDef];exact cc _ (by omega) (by omega) (by omega) (by omega) (.inr (by omega)))
  have idBound (r : NativeReplacementTree.Row) (hr : r∈namedRows t rs) : r.2 < N := by
    apply bounds
    change r.2∈(pack t rs).1
    rw [←rowIds]
    exact List.mem_map_of_mem hr
  exact {
    arena := enough
    start := by omega
    capacity := capUsed
    bufferBeyond := by omega
    sideBeyond := by omega
    bufFit := by rw [rowCount];omega
    bitFit := by omega
    rowsFit := by rw [aR];exact rowsFit
    count := by have h := rowsFit;rw [rowCount] at h;simp [SignatureArena.optCount];rw [aR,rowCount];omega
    cut := by omega
    remove := by omega
    text := by have h := (shapeSide nextSide).1;simp [MeasuredSequence.flatten,NativeMeasuredSplice.rawMass] at h ⊢;rw [aR];exact h
    height := by simpa [SignatureArena.optCount] using heightFit
    sourceKind := by simp [MeasuredSequence.flatten]
    sound := by intro x hx;simp at hx
    oldTree := by simp only [SignatureArena.optionPlaced];rw [cv 44 (.inl (by omega))];exact bind.empty.1
    oldReady := healthy
    rootReady := trivial
    entries := fun r hr => ⟨(shapeSide nextSide).2 r hr,by have := idBound r hr;omega,by have := idBound r hr;omega⟩
    bits := by
      intro r hr
      have := idBound r hr
      rw [cv _ (.inr (by omega)),bind.frameWords _ (by omega) (by omega)]
      exact bits r hr
    inputWords := by
      rw [bufferNamed]
      refine wordsMove wordsU fun i hi => ?_
      rw [recordLength] at hi
      rw [cv _ (.inr (by omega)),bind.frameWords _ (by omega) (by omega)]
      simp only [observe]
      rw [uv _ (by omega) (.inr (by omega)) (.inr (by omega)) (by omega)]
    reg6 := by rw [cv 6 (.inl (by omega)),bind.source];simp only [observe];rw [v6];exact u6
    reg45 := by rw [cv 45 (.inl (by omega))];exact bind.empty.2.1
    reg46 := by rw [cv 46 (.inl (by omega))];exact bind.next.1
    reg47 := by rw [cv 47 (.inl (by omega))];exact bind.empty.2.2
    reg48 := by rw [cv 48 (.inl (by omega))];exact bind.next.2.1
    reg49 := by rw [cv 49 (.inl (by omega))];exact bind.next.2.2.1
    reg57 := by rw [cv 57 (.inl (by omega)),bind.span.1,rowCount];omega
    reg58 := by rw [cv 58 (.inl (by omega))];exact bind.span.2
    reg59 := by rw [cv 59 (.inl (by omega))];exact bind.next.2.2.2 }
