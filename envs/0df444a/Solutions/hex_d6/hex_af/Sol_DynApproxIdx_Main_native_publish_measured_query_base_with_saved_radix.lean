-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_measured_query_base_with_saved_radix
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:34:15.437315+00:00
-- url     : https://prove2.me/submissions/2b6db039-d225-4e72-b4ad-955144431f25

import Definitions.hex_6a.hex_0a.Def_DynApproxIdx_Main_NativePublishMeasuredQueryBaseRadix
import Theorems.hex_e7.hex_04.Thm_DynApproxIdx_Main_native_construct_measured_fixed_scale_query_base
import Theorems.hex_fd.hex_36.Thm_DynApproxIdx_Main_native_publish_query_layer_across_separated_bands
import Theorems.hex_95.hex_ef.Thm_DynApproxIdx_Main_native_transport_measured_tree_result
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativePublishMeasuredQueryBase DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.OrderedNameTable (Table)
open DynApproxIdx.Main.NumericParsePass (Item pack spells)
open DynApproxIdx.Main.SignatureArena (optionPlaced placed encode)
open DynApproxIdx.Main.SignatureProvenance (roots)
open DynApproxIdx.Main.NativeBuildQueryBase (tokenRows unitWidth runSide)
open DynApproxIdx.Main.NativeConstructMeasuredQueryBase (seed firstTree)
open DynApproxIdx.Main.NativeBindQueryIngress (zeroSide names height)
open DynApproxIdx.Main.NativeQueryLetterDescriptors (items)
open DynApproxIdx.Main.FixedScaleQueryArena (arena limit frame widthPlane sourceA directory)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAddress rowAt)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeMeasuredSplice (Enough Healthy)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)
set_option maxHeartbeats 4000000

private theorem rootFloor {R B top p : ℕ} {m : ℕ→ℕ} (x : SignatureArena.Bin)
    (placed : SignatureArena.placed B R top m p x) : ∀j∈roots m p x,128 ≤ j := by
  induction x generalizing p with
  | tip k id =>
    intro j h
    change j∈({p} : Finset ℕ) at h
    exact (Finset.mem_singleton.mp h).symm ▸ placed.1
  | fork deg a b ha hb =>
    intro j h
    change j∈insert p (roots m (m (p+5)) a ∪ roots m (m (p+6)) b) at h
    rcases Finset.mem_insert.mp h with rfl|sub
    · exact placed.1
    · rcases Finset.mem_union.mp sub with aa|bb
      · exact ha placed.2.2.2.1 j aa
      · exact hb placed.2.2.2.2 j bb

private theorem nameBounds {L : List ParseSymbol} {ids : List ℕ} {symbols : List ParseSymbol}
    (spelled : spells L ids symbols) : ∀id∈ids,id<L.length := by
  induction spelled with
  | nil => simp
  | cons h hs ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hI
    · exact (List.getElem?_eq_some_iff.mp h).choose
    · exact ih i hI
private theorem letterSpans (P : List ℕ) :
    NativeInternedParsePass.spans unitWidth (items P) (P.map ParseSymbol.letter) := by
  induction P with
  | nil=>exact .nil
  | cons p P ih=>exact .cons rfl ih
private theorem namedLength (w : ℕ→ℕ) (t : Table) (xs : List Item) :
    (NativeNumericBatch.named w t xs).length=6*xs.length := by
  have filledLen (x : Item) (id : ℕ) : (NativeNumericBatch.filled w x id).length=6 := by
    cases x with
    | keep id => rfl
    | make key => cases key <;> rfl
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp [NativeNumericBatch.named,filledLen,ih,Nat.mul_succ,Nat.add_comm]

private theorem rawReg {j : ℕ} (big : 128 ≤ j) :
    j∉NativeReplacementTree.regs ∧ j∉NativeMeasuredSplice.registers := by
  simp [NativeReplacementTree.regs,NativeMeasuredSplice.registers,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,
    SignatureArena.joinWorkRegs]
  omega

theorem solution : NativePublishMeasuredQueryBaseRadix.Spec := by
  constructor
  · intro R B U H top dict t L L' P s initial a f
    let V:=limit U H
    let n:=P.length
    let D:=directory U H
    let q:=NativeBindQueryIngress.named U H
    let wb:=widthPlane U H
    let dst:=sourceA U H
    let bs:=zeroSide U H
    let N:=names U H
    let rows:=items P
    let syms:=P.map ParseSymbol.letter
    obtain ⟨large,size,fit⟩:=initial.measured.size
    obtain ⟨bLow,bFit,df⟩:=initial.measured.radix
    obtain ⟨topFloor,allocation⟩:=initial.measured.range
    have VU : U ≤ V := by dsimp [V];unfold limit;omega
    have hbound : H ≤ V := by
      have bound : H ≤ NativePermanentEditLayout.start U H := by
        unfold NativePermanentEditLayout.start
        exact (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
      dsimp [V];unfold limit NativePermanentEditLayout.inverse;omega
    have fFloor : 128 ≤ f := by dsimp [f,frame];omega
    have fFit : f+32<R := by dsimp [f,frame];omega
    have rowsSize : rows.length=n := by simp [rows,n,items]
    have nFit : N ≤ U := Nat.div_le_self _ _
    have boundNames : L'.length ≤ U := initial.measured.vocabulary.trans nFit
    have shape : a.limit=V ∧ a.C=2*V ∧ a.jobs=70*V ∧ a.R=R ∧ a.B=B := ⟨rfl,rfl,rfl,rfl,rfl⟩
    have geometry : D=72*V ∧ wb=74*V ∧ dst=76*V ∧ q=77*V ∧ f=80*V ∧ bs=81*V := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨limEq,compEq,jobEq,rEq,bEq⟩:=shape
    obtain ⟨dEq,wEq,dstEq,qEq,fEq,bsEq⟩:=geometry
    have layout : Enough a := by
      change B<R ∧ 128 ≤ V ∧ V ≤ 2*V ∧ base (2*V) V+32 ≤ 70*V ∧ 70*V+V+1<R ∧ height H+1<R
      unfold base height
      omega
    obtain ⟨u,save,spilled,uf,ui,uo,uFrame⟩:=native_save_and_restore_errata_call_frame.1
      R f 30 [1] s fFloor (by simp;omega) initial.measured.position.2.1 (by
        intro j hj
        have h : j=1 := by simpa using hj
        subst j
        exact ⟨by decide,initial.heldRadix.symm ▸ bFit⟩)
    have saved : u.mem (f+30)=B := by simpa [initial.heldRadix] using spilled 0 (by change 0 < 1;decide)
    have beforeSave (j : ℕ) (off : j≠f+30) : u.mem j=s.mem j := uFrame j (by simp;omega)
    have inputU : NativeConstructMeasuredQueryBase.Input R B U H top dict t L L' P u := by
      refine { initial.measured with position := ?_, frameAt := ?_, zeroBits := ?_, namedRows := ?_, virgin := ?_ }
      · obtain ⟨topAt,frameAt,mAt⟩:=initial.measured.position
        exact ⟨(beforeSave _ (by omega)).trans topAt,uf,
          (beforeSave _ (by change 155≠f+30;omega)).trans mAt⟩
      · obtain ⟨a₂,a₂₆,a₂₈⟩:=initial.measured.frameAt
        exact ⟨(beforeSave _ (by omega)).trans a₂,(beforeSave _ (by omega)).trans a₂₆,(beforeSave _ (by omega)).trans a₂₈⟩
      · intro j hj
        rw [beforeSave _ (by change bs+j≠f+30;omega)]
        exact initial.measured.zeroBits j hj
      · intro j hj
        have small : j< 6*n := by
          have h := namedLength unitWidth t (items P)
          rw [show (items P).length=n from rowsSize] at h
          omega
        exact (beforeSave _ (by change q+j≠f+30;omega)).trans (initial.measured.namedRows j hj)
      · have clean (p : ℕ) (hp : p < V) (offset : ℕ) (small : offset≤ 19) :
            u.mem (base a.C p+offset)=s.mem (base a.C p+offset) := by
          apply beforeSave
          rw [compEq]
          unfold base
          omega
        refine ⟨by simp,?_,?_⟩
        · intro p hp
          rw [show (seed R B U H).C=a.C from rfl,←Nat.add_zero (base a.C p),clean p hp 0 (by decide),Nat.add_zero]
          exact initial.measured.virgin.2.1 p hp
        · intro p htop hp
          rw [show (seed R B U H).C=a.C from rfl,clean p hp 19 (by decide)]
          exact initial.measured.virgin.2.2 p htop hp
    obtain ⟨work,nodes,seen,v,time,alloc,construct,measured,vf,vd,vControls,vPlan,sizeRoot,vi,vo,vKeep⟩:=
      native_construct_measured_fixed_scale_query_base.1 R B U H top dict t L L' P u inputU
    let root:=v.mem 54
    let rp:=row U H n root
    have totalBound : top+nodes ≤ V := (Nat.add_le_add_left alloc _).trans allocation
    have rootFit : root < R := by
      change (root=0 ∧ P=[]) ∨ (128 ≤ root ∧ root+13 ≤ top+nodes ∧ v.mem (root+12)=n) at sizeRoot
      rcases sizeRoot with h|h <;> omega
    have safe (j : ℕ) (hi : 128 ≤ j) (apart : j<f ∨ f+22 ≤ j)
        (bands : j< top ∨ a.jobs+a.limit ≤ j) : v.mem j=u.mem j := by
      have regs := rawReg hi
      have disjoint : ¬NativeCompiledParseEdit.changed a top (top+nodes) j := by
        unfold NativeCompiledParseEdit.changed NativeMeasuredSplice.touched base
        simp [regs.1,regs.2]
        rcases bands with l|r <;> omega
      exact vKeep j hi (by omega) (by unfold NativeBindMeasuredQueryBase.writes;omega) disjoint
    have before (j : ℕ) (hi : 128 ≤ j) (small : j< top) : v.mem j=s.mem j :=
      (safe j hi (.inl (by omega)) (.inl small)).trans (beforeSave _ (by omega))
    have radixAt : v.mem (f+30)=B := (safe _ (by omega) (.inr (by omega)) (.inr (by omega))).trans saved
    have rowsBase : rowAddress D 0=D := by simp [rowAddress]
    have parentRoom : NativePatchRelay.Layout R q dst wb bs rows.length L'.length := by
      constructor
      all_goals try rw [rowsSize]
      all_goals first | omega | (unfold NativePatchRelay.sep;omega)
    have trueRow : ∀v∈rp.words,v<R := by
      intro j hj
      change j∈[root,n,0,bs,a.C] at hj
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
      rcases hj with h|h|h|h|h <;> rw [h] <;> omega
    have rootRows : (rp.source=0 ∧ rp.population=0) ∨ (128 ≤ rp.source ∧ v.mem (rp.source+12)=rp.population) := by
      change (root=0 ∧ n=0) ∨ (128 ≤ root ∧ v.mem (root+12)=n)
      rcases sizeRoot with h|h
      · exact .inl ⟨h.1,by simp [n,h.2]⟩
      · exact .inr ⟨h.1,h.2.2⟩
    have frameControls : wordsAt v.mem f [rp.side,rp.companion] := by
      intro j hj
      have h : j=0 ∨ j=1 := by simp at hj;omega
      rcases h with rfl|rfl <;> exact vControls _ (by change _ < 4;decide)
    have buffer : wordsAt v.mem q (NativeNumericBatch.named unitWidth t rows) := by
      intro j hj
      have small : j < 6*n := by rw [namedLength,rowsSize] at hj;exact hj
      exact (safe _ (by omega) (.inl (by omega)) (.inr (by omega))).trans
        ((beforeSave _ (by omega)).trans (initial.measured.namedRows j hj))
    have widthImage : NativePatchRelay.widthPlane wb v.mem L := by
      intro j sym hs
      have jFit : j < L'.length :=
        (List.getElem?_eq_some_iff.mp hs).1.trans_le (List.IsPrefix.length_le initial.measured.models.2.1)
      exact (safe _ (by omega) (.inl (by omega)) (.inr (by omega))).trans
        ((beforeSave _ (by omega)).trans (initial.widths j sym hs))
    have bitImage : ∀j∈(pack t rows).1,v.mem (bs+j)=NativePatchRelay.bit runSide j := by
      intro j hj
      have fits : j<N := (nameBounds initial.measured.models.2.2.2 _ hj).trans_le initial.measured.vocabulary
      exact (safe _ (by omega) (.inr (by omega)) (.inr (by omega))).trans
        ((beforeSave _ (by omega)).trans (initial.measured.zeroBits j fits))
    have fitSyms : ∀x∈syms,x.spell.length<R := by
      intro x hx
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
      change 1<R
      omega
    have relay : NativeContinueSeparatedQueryFrame.Input R f D 0 (q+6*n) q wb dst (dst+U) dict
        rp unitWidth runSide t rows L L' syms v := by
      refine ⟨⟨by omega,fFloor,by omega,by omega,by omega,df⟩,
        ⟨vf,frameControls,vd,by simpa only [rowsBase] using vPlan⟩,⟨by rw [rowsBase];omega,by rw [rowsBase];omega,trueRow,rowsSize.symm⟩,
        ⟨rfl,rootRows⟩,⟨parentRoom,by rw [rowsSize]⟩,?_,?_,buffer,widthImage,bitImage⟩
      · rw [rowsBase,rowsSize]
        change D+5 ≤ min q dst ∧ D+5 ≤ f ∧ dst+3*n ≤ f ∧ wb+L'.length ≤ f ∧
          (D+5 ≤ wb ∨ wb+L'.length ≤ D) ∧ (D+5 ≤ bs ∨ bs+L'.length ≤ D)
        exact ⟨by omega,by omega,by omega,by omega,.inl (by omega),.inl (by omega)⟩
      · exact ⟨initial.measured.models.1,initial.measured.models.2.1,initial.measured.models.2.2.1,
          initial.measured.models.2.2.2,letterSpans P,fitSyms⟩
    obtain ⟨w,relayWork,published,widths,data,w50,w57,w58,w59,w60,w62,w63,wi,wo,wFrame⟩:=
      native_publish_query_layer_across_separated_bands.1 R f D 0 (q+6*n) q wb dst (dst+U) dict rp unitWidth runSide t rows L L' syms v relay
    have kept (j : ℕ) (low : j=6 ∨ j=54 ∨ (128 ≤ j ∧ j < a.jobs) ∨ f+30 ≤ j) : w.mem j=v.mem j := by
      apply wFrame
      have h : ∀id∈(pack t rows).1,id < L'.length := nameBounds initial.measured.models.2.2.2
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [NativeContinueSeparatedQueryFrame.regs]
        omega
      · simp [NativePatchRelay.regs]
        omega
      · rw [rowsBase];omega
      · rw [rowsSize];omega
      · intro id hid;have := h id hid;omega
    have held : w.mem (f+30)=B := (kept _ (.inr (.inr (.inr (by omega))))).trans radixAt
    have heldWords : wordsAt w.mem (f+30) [B] := by
      intro i hi
      have iz : i=0 := by simp at hi;omega
      subst i
      simpa using held
    obtain ⟨d,restore,registers,dfin,di,doo,dFrame⟩:=native_save_and_restore_errata_call_frame.2.1
      R f 30 [1] [B] w fFloor (by simp;omega) w63 rfl (by decide) (by decide) (by simp [bFit]) heldWords
    have unchanged (j : ℕ) (off : j≠1) : d.mem j=w.mem j := dFrame j (by simpa)
    have measuredEnd := native_transport_measured_tree_result .runs a top nodes (firstTree t P) seen v d layout totalBound measured
      ((unchanged 6 (by decide)).trans (kept 6 (.inl rfl))) ((unchanged 54 (by decide)).trans (kept 54 (.inr (.inl rfl))))
      (fun j hj endJobs=>(unchanged j (by omega)).trans (kept j (.inr (.inr (.inl ⟨hj,endJobs⟩)))))
    have dictionary : optionPlaced B R (top+nodes) d 50 (pack t rows).2 := by
      have finalPtr : d.mem 50=dict := (unchanged 50 (by decide)).trans w50
      have keepBelow (j : ℕ) (lo : 128 ≤ j) (hi : j< top) : d.mem j=s.mem j :=
        (unchanged j (by omega)).trans ((kept j (.inr (.inr (.inl ⟨lo,by omega⟩)))).trans (before j lo hi))
      have old := initial.dictionary
      cases eq : (pack t rows).2 with
      | none =>
        change (pack t (items P)).2=none at eq
        rw [eq] at old
        change s.mem (f+2)=0 at old
        exact finalPtr.trans (initial.measured.frameAt.1.symm.trans old)
      | some x =>
        change (pack t (items P)).2=some x at eq
        rw [eq] at old
        change placed B R top s.mem (s.mem (f+2)) (encode x) at old
        rw [initial.measured.frameAt.1] at old
        change placed B R (top+nodes) d.mem (d.mem 50) (encode x)
        rw [finalPtr]
        exact (native_preserve_signature_heap_frame B R top 128 B (top+nodes) dict s d (encode x)
          old le_rfl (by omega) (rootFloor _ old) keepBelow).1
    rw [rowsSize] at w57
    have linked : BEval R program s (1+(work+((10*rows.length+20)+1))) d :=
      .seq save (.seq construct (.seq relayWork restore))
    change work ≤ 33+NativeCompiledParseEdit.duration a none 0 0 unitWidth runSide (tokenRows t P) at time
    refine ⟨_,nodes,root,seen,d,by rw [rowsSize];change _ ≤ 55+NativeCompiledParseEdit.duration a none 0 0 unitWidth runSide (tokenRows t P)+10*n;omega,alloc,linked,measuredEnd,
      (unchanged 54 (by decide)).trans (kept 54 (.inr (.inl rfl))),?_,?_,?_,registers 0 1 B rfl rfl,(unchanged _ (by omega)).trans held,
      (unchanged 50 (by decide)).trans w50,dictionary,(unchanged 57 (by decide)).trans w57,
      (unchanged 58 (by decide)).trans w58,(unchanged 59 (by decide)).trans w59,
      (unchanged 60 (by decide)).trans w60,(unchanged 62 (by decide)).trans w62,dfin,
      di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · intro i
      exact (unchanged _ (by rw [rowsBase];omega)).trans (published i)
    · intro j sym hj
      exact (unchanged _ (by omega)).trans (widths j sym hj)
    · intro i hi
      exact (unchanged _ (by omega)).trans (data i hi)
    · intro j h
      obtain ⟨floor,spare,call,controls,heap,relay⟩:=h
      exact (unchanged j (by omega)).trans
        ((wFrame j relay).trans ((vKeep j floor call controls heap).trans (beforeSave j spare)))
  · have one : ∀j∈([1] : List ℕ),j< 63 := by simp
    have x := native_save_and_restore_errata_call_frame.2.2 30 [1] one
    exact ⟨x.1,native_construct_measured_fixed_scale_query_base.2,
      native_publish_query_layer_across_separated_bands.2 false,x.2⟩
