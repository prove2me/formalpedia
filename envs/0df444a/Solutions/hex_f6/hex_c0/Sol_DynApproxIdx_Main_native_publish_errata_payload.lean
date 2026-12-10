-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_errata_payload
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:44:31.829306+00:00
-- url     : https://prove2.me/submissions/0300e453-7e59-4f14-b17f-042305106e43

import Definitions.hex_bb.hex_df.Def_DynApproxIdx_Main_NativePublishErrataPayload

open DynApproxIdx.Main DynApproxIdx.Main.NativePublishErrataPayload DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeCatalogSlice (Slice words)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data extent spell)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2



private theorem dataLength (xs : List Slice) : (data xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [data,words] at ih ⊢
    omega

private theorem dropData (xs : List Slice) (i : ℕ) : (data xs).drop (6*i)=data (xs.drop i) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [data]
    | cons x xs =>
      change (words x++data xs).drop (6*(i+1))=data (xs.drop i)
      rw [List.drop_append]
      have h : (words x).length=6 := rfl
      rw [List.drop_eq_nil_of_le (by rw [h];omega),List.nil_append,h,show 6*(i+1)-6=6*i by omega,ih]

private theorem atHead {src : ℕ} {xs rest : List Slice} {x : Slice} (s : NatState) (i : ℕ)
    (tail : xs.drop i=x::rest) (atAll : wordsAt s.mem src (data xs)) :
    wordsAt s.mem (src+6*i) (words x) := by
  intro j hj
  have sub : (data xs).drop (6*i)=words x++data rest := by rw [dropData,tail];rfl
  have t : (data xs)[6*i+j]?=some (words x)[j] := by
    have r := congrArg (fun z : List ℕ=>z[j]?) sub
    rw [List.getElem?_drop,List.getElem?_append_left hj,List.getElem?_eq_getElem hj] at r
    exact r
  have pos := (List.getElem?_eq_some_iff.mp t).choose
  have eval := (List.getElem?_eq_some_iff.mp t).choose_spec
  have h := atAll (6*i+j) pos
  rw [getElem!_pos (data xs) (6*i+j) pos,eval,←getElem!_pos (words x) j hj] at h
  simpa [Nat.add_assoc] using h

private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2


private theorem spellLength (back : Bool) (xs : List Slice)
    (good : ∀ x∈xs,NativeAnchorKeyCompare.endpoint back x.doc.word.length x.start x.size) :
    (spell back xs).length=extent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := good x (List.mem_cons_self ..)
    have width : (NativeCatalogSlice.view back x).length=x.size := by
      cases back <;> simp only [NativeCatalogSlice.view,NativeAnchorKeyCompare.oriented,NativeAnchorKeyCompare.endpoint,
        if_true,if_false,Bool.false_eq_true,List.length_take,List.length_reverse,List.length_drop] at * <;> omega
    change (NativeCatalogSlice.view back x++spell back xs).length=x.size+extent xs
    rw [List.length_append,width,ih (fun y mem=>good y (List.mem_cons_of_mem _ mem))]

private theorem regs {R i size vec total : ℕ} (s : NatState) (p : s.mem 17=i) (q : s.mem 12=size)
    (r : s.mem 10=vec) (t : s.mem 18=total) (f : i<R) (g : size<R) (h : vec<R) (a : total<R) :
    val R s (reg 17) i ∧ val R s (reg 12) size ∧ val R s (reg 10) vec ∧ val R s (reg 18) total :=
  ⟨regVal s 17 i (by decide) p f,regVal s 12 size (by decide) q g,
    regVal s 10 vec (by decide) r h,regVal s 18 total (by decide) t a⟩

private theorem next {R vec : ℕ} {xs : List Slice} (pending : List Slice) (i total : ℕ) (s : NatState)
    (vl : 128 ≤ vec) (vh : vec+6*xs.length < R) (cap : extent xs < R)
    (tail : xs.drop i=pending) (left : i+pending.length=xs.length) (bound : total+extent pending ≤ extent xs)
    (cursor : s.mem 17=i) (lengthReg : s.mem 12=xs.length) (source : s.mem 10=vec) (accum : s.mem 18=total)
    (stored : wordsAt s.mem vec (data xs)) :
    ∃ d,BEval R measureLoop s (3*pending.length+1) d ∧ d.mem 18=total+extent pending ∧ d.input=s.input ∧
      d.output=s.output ∧ ∀j,j≠17 → j≠18 → d.mem j=s.mem j := by
  obtain ⟨vi,vn,vv,vt⟩:=regs (R:=R) s cursor lengthReg source accum (by omega) (by omega) (by omega) (by omega)
  induction pending generalizing i total s with
  | nil =>
    have eq : i=xs.length := by simpa using left
    refine ⟨s,.stop ⟨vi.2,vn.2⟩ (by rw [vi.1,vn.1,eq]),?_,rfl,rfl,fun _ _ _=>rfl⟩
    simpa [extent] using accum
  | cons x xs' ih =>
    have ilim : i < xs.length := by simp at left;omega
    have cell : s.mem (vec+6*i+5)=x.size := by
      have value:=atHead s i tail stored 5 (by change 5 < 6;decide)
      simpa only [words,List.getElem!_cons_succ,List.getElem!_cons_zero] using value
    have sum : total+x.size+extent xs' ≤ extent xs := by simpa [extent,Nat.add_assoc] using bound
    let a:=s.put 18 (total+x.size)
    let u:=a.put 17 (i+1)
    have symbol : val R s (Expr.load (reg 10+6*reg 17+5)) x.size := by
      have loc : (reg 10+6*reg 17+5).eval s.mem=vec+6*i+5 := by
        change s.mem 10+6*s.mem 17+5=_
        rw [source,cursor]
      refine ⟨(congrArg s.mem loc).trans cell,?_,?_,?_⟩
      · exact ⟨⟨vv.2,by change 6 < R;omega,vi.2⟩,by change 5 < R;omega⟩
      · rw [loc]
        exact Or.inr (by omega)
      · rw [loc,cell]
        omega
    have firstArg : val R s (reg 18+Expr.load (reg 10+6*reg 17+5)) (total+x.size) := by
      refine ⟨?_,vt.2,symbol.2⟩
      change (reg 18).eval s.mem+(Expr.load (reg 10+6*reg 17+5)).eval s.mem=_
      rw [vt.1,symbol.1]
    have first : BEval R measureOne s 1 a := putValue firstArg
    have advanceArg : val R a (reg 17+1) (i+1) := by
      refine ⟨?_,(regVal a 17 i (by decide) cursor (by omega)).2,by change 1 < R;omega⟩
      change a.mem 17+1=i+1
      exact congrArg (·+1) cursor
    have advance : BEval R (incr 17) a 1 u := putValue advanceArg
    have coarse : BEval R (.seq measureOne (incr 17)) s 2 u := .seq first advance
    have keep (j : ℕ) (no : j≠17) (nb : j≠18) : u.mem j=s.mem j := by
      simp [u,a,NatState.put,Function.update_of_ne no,Function.update_of_ne nb]
    have tailU : xs.drop (i+1)=xs' := by rw [←List.tail_drop,tail,List.tail_cons]
    have leftU : i+1+xs'.length=xs.length := by simp at left;omega
    have ci : u.mem 17=i+1 := by simp [u,NatState.put]
    have cu : u.mem 18=total+x.size := by simp [u,a,NatState.put]
    have nu := (keep 12 (by decide) (by decide)).trans lengthReg
    have su := (keep 10 (by decide) (by decide)).trans source
    have storeU : wordsAt u.mem vec (data xs) :=
      fun j hj=>(keep _ (by omega) (by omega)).trans (stored j hj)
    have ⟨iu,nuval,suval,au⟩:=regs (R:=R) u ci nu su cu (by omega) (by omega) (by omega) (by omega)
    obtain ⟨d,more,found,ip,ot,preserve⟩:=ih (i+1) (total+x.size) u tailU leftU sum ci nu su cu storeU iu nuval suval au
    have run : BEval R measureLoop s (1+2+(3*xs'.length+1)) d :=
      .more ⟨vi.2,vn.2⟩ (by rw [vi.1,vn.1];exact ilim) coarse more
    refine ⟨d,?_,?_,ip,ot,fun j no nb=>(preserve j no nb).trans (keep j no nb)⟩
    · convert run using 1
      simp
      omega
    · simpa [extent,Nat.add_assoc] using found

private theorem measuring {R vec xs} (s : NatState) (lo : 128 ≤ vec) (hi : vec+6*xs.length < R) (cap : extent xs < R)
    (nReg : s.mem 12=xs.length) (srcReg : s.mem 10=vec) (stored : wordsAt s.mem vec (data xs)) :
    ∃ d,BEval R measure s (3*xs.length+3) d ∧ d.mem 18=extent xs ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠17 → j≠18 → d.mem j=s.mem j := by
  let a:=s.put 17 0
  let u:=a.put 18 0
  have pos : 0 < R := by omega
  have first : BEval R (.set 17 0) s 1 a := .set pos
  have second : BEval R (.set 18 0) a 1 u := .set pos
  have keep (j : ℕ) (ni : j≠17) (na : j≠18) : u.mem j=s.mem j := by
    simp [u,a,NatState.put,Function.update_of_ne ni,Function.update_of_ne na]
  obtain ⟨d,run,found,ip,ot,frame⟩:=next xs 0 0 u lo hi cap (by simp) (by simp) (by simp)
    (by simp [u,a,NatState.put]) ((keep 12 (by decide) (by decide)).trans nReg) ((keep 10 (by decide) (by decide)).trans srcReg)
    (by simp [u,NatState.put]) (fun j hj=>(keep _ (by omega) (by omega)).trans (stored j hj))
  have whole : BEval R measure s (2+(3*xs.length+1)) d := .seq (.seq first (.seq second (.skip _))) run
  exact ⟨d,by convert whole using 1; omega,by simpa using found,
    ip,ot,fun j ni na=>(frame j ni na).trans (keep j ni na)⟩

private theorem placing {R row ref vec owner n len : ℕ} (s : NatState)
    (rl : 128 ≤ row) (rh : row+4 < R) (fl : 128 ≤ ref) (fh : ref < R) (apart : ref < row ∨ row+4 ≤ ref)
    (v : s.mem 10=vec) (vn : vec < R) (nreg : s.mem 12=n) (nb : n < R)
    (r : s.mem 14=row) (o : s.mem 15=owner) (ob : owner < R) (f : s.mem 16=ref)
    (l : s.mem 18=len) (lb : len < R) :
    ∃ d,BEval R place s 5 d ∧ wordsAt d.mem row [vec,n,len,owner] ∧ d.mem ref=row ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠ref → (j < row ∨ row+4 ≤ j) → d.mem j=s.mem j := by
  let a:=s.put row vec
  let b:=a.put (row+1) n
  let c:=b.put (row+2) len
  let e:=c.put (row+3) owner
  let d:=e.put ref row
  have preserveOne (z : NatState) (p x : ℕ) (lo : 128 ≤ p) (j : ℕ) (small : j < 128) :
      (z.put p x).mem j=z.mem j := by simp [NatState.put,Function.update_of_ne (by omega : j≠p)]
  have pa (j : ℕ) (small : j < 128) := preserveOne s row vec rl j small
  have pb (j : ℕ) (small : j < 128) := (preserveOne a (row+1) n (by omega) j small).trans (pa j small)
  have pc (j : ℕ) (small : j < 128) := (preserveOne b (row+2) len (by omega) j small).trans (pb j small)
  have pe (j : ℕ) (small : j < 128) := (preserveOne c (row+3) owner (by omega) j small).trans (pc j small)
  have v14 (z : NatState) (keep : ∀j,j < 128 → z.mem j=s.mem j) : val R z (reg 14) row :=
    regVal z 14 row (by decide) ((keep 14 (by decide)).trans r) (by omega)
  have address (z : NatState) (keep : ∀j,j < 128 → z.mem j=s.mem j) (i : ℕ) (ib : i < 4) :
      val R z (reg 14+Expr.lit i) (row+i) := by
    refine ⟨?_,(v14 z keep).2,by change i < R;omega⟩
    change z.mem 14+i=_
    rw [←r,keep 14 (by decide)]
  have first : BEval R (.store (reg 14) (reg 10)) s 1 a :=
    storeValue (v14 s (by simp)) (regVal s 10 vec (by decide) v vn) rl
  have second : BEval R (.store (reg 14+1) (reg 12)) a 1 b :=
    storeValue (address a pa 1 (by decide)) (regVal a 12 n (by decide) ((pa 12 (by decide)).trans nreg) nb) (by omega)
  have third : BEval R (.store (reg 14+2) (reg 18)) b 1 c :=
    storeValue (address b pb 2 (by decide)) (regVal b 18 len (by decide) ((pb 18 (by decide)).trans l) lb) (by omega)
  have fourth : BEval R (.store (reg 14+3) (reg 15)) c 1 e :=
    storeValue (address c pc 3 (by decide)) (regVal c 15 owner (by decide) ((pc 15 (by decide)).trans o) ob) (by omega)
  have fifth : BEval R (.store (reg 16) (reg 14)) e 1 d :=
    storeValue (regVal e 16 ref (by decide) ((pe 16 (by decide)).trans f) fh) (v14 e pe) fl
  refine ⟨d,.seq first (.seq second (.seq third (.seq fourth (.seq fifth (.skip _))))),?_,
    by simp [d,NatState.put],rfl,rfl,?_⟩
  · intro j jb
    change j < 4 at jb
    interval_cases j
    · change d.mem (row+0)=vec
      simp [d,e,c,b,a,NatState.put,Function.update_of_ne (by omega : row≠ref)]
    · change d.mem (row+1)=n
      simp [d,e,c,b,NatState.put,Function.update_of_ne (by omega : row+1≠ref)]
    · change d.mem (row+2)=len
      simp [d,e,c,NatState.put,Function.update_of_ne (by omega : row+2≠ref)]
    · change d.mem (row+3)=owner
      simp [d,e,NatState.put,Function.update_of_ne (by omega : row+3≠ref)]
  · intro j no off
    simp [d,e,c,b,a,NatState.put,Function.update_of_ne no,Function.update_of_ne (by omega : j≠row+3),
      Function.update_of_ne (by omega : j≠row+2),Function.update_of_ne (by omega : j≠row+1),
      Function.update_of_ne (by omega : j≠row)]

theorem solution : NativePublishErrataPayload.Spec := by
  constructor
  · intro back R row ref vec owner xs s ready entry
    have vl:=ready.vectorLo
    have vh:=ready.vectorHi
    obtain ⟨v,n,r,o,f⟩:=ready.regs
    obtain ⟨a,m,got,ai,ao,keep⟩:=measuring s vl vh ready.extentFit n v ready.stored
    have atReg (j x : ℕ) (no : j≠17) (na : j≠18) (eq : s.mem j=x) : a.mem j=x := (keep j no na).trans eq
    obtain ⟨d,p,stored,refD,di,doo,frame⟩:=placing a ready.rowLo ready.rowHi ready.refLo ready.refHi ready.separate.2.1
      (atReg 10 vec (by decide) (by decide) v) (by omega) (atReg 12 xs.length (by decide) (by decide) n) (by omega)
      (atReg 14 row (by decide) (by decide) r) (atReg 15 owner (by decide) (by decide) o) ready.ownerHi
      (atReg 16 ref (by decide) (by decide) f) got ready.extentFit
    have whole : BEval R program s ((3*xs.length+3)+5) d := .seq m p
    have lengthEq : (entry.key.text back).length=extent xs := spellLength back xs ready.slices
    have serialize : entry.descriptor back=[vec,xs.length,extent xs,owner] := by
      change [vec,xs.length,(entry.key.text back).length,owner]=_
      rw [lengthEq]
    refine ⟨d,by simpa [Nat.add_assoc] using whole,by rwa [serialize],refD,?_,di.trans ai,doo.trans ao,
      fun j no na nf off=>(frame j nf off).trans (keep j no na)⟩
    intro j within
    have b : j < 6*xs.length := by simpa only [dataLength] using within
    obtain ⟨rOff,_,fOff⟩:=ready.separate
    exact (frame _ (by omega) (by omega)).trans ((keep _ (by omega) (by omega)).trans (ready.stored j within))
  · dsimp [program,NativePublishErrataPayload.measure,measureLoop,measureOne,place,cmds,incr,Cmd.room,Expr.need]
    decide
