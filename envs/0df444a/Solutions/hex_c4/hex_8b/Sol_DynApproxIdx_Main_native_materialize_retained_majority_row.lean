-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_retained_majority_row
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:10:19.22937+00:00
-- url     : https://prove2.me/submissions/3830bc65-a616-45af-a345-0e79a416853f

import Definitions.hex_c7.hex_92.Def_DynApproxIdx_Main_NativeRetainedMajorityRow
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window
import Theorems.hex_f6.hex_c0.Thm_DynApproxIdx_Main_native_publish_errata_payload

open DynApproxIdx.Main DynApproxIdx.Main.NativeRetainedMajorityRow DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeCatalogSlice (Slice)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data window extent spell)
open DynApproxIdx.Main.NativeAnchorKeyCompare (endpoint oriented)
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

private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]

private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩

private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem spellLength (back : Bool) (xs : List Slice) (good : NativeErrataSliceCopies.valid back xs) :
    (spell back xs).length=extent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := good x (List.mem_cons_self ..)
    have width : (NativeCatalogSlice.view back x).length=x.size := by
      cases back <;> simp only [NativeCatalogSlice.view,oriented,endpoint,if_true,if_false,Bool.false_eq_true,List.length_take,
        List.length_reverse,List.length_drop] at * <;> omega
    change (NativeCatalogSlice.view back x++spell back xs).length=x.size+extent xs
    rw [List.length_append,width,ih (fun y mem=>good y (List.mem_cons_of_mem _ mem))]

private theorem configure {back R g table id keep dst row link key s}
    (ready : Input back R g table id keep dst row link key s) :
    ∃ u,BEval R prepare s 6 u ∧ u.mem 0=key.vector ∧ u.mem 1=key.slices.length ∧ u.mem 2=0 ∧
      u.mem 3=keep ∧ u.mem 4=dst ∧ u.input=s.input ∧ u.output=s.output ∧
      ∀j,5 ≤ j → j≠33 → u.mem j=s.mem j := by
  obtain ⟨glo,ghi⟩:=ready.header
  obtain ⟨tabLo,tabHi,kLo,kHi⟩:=ready.bounds
  obtain ⟨vLo,vHi,dLo,dHi⟩:=ready.vector
  obtain ⟨gReg,tabReg,idReg,kReg,dstReg,_,_⟩:=ready.registers
  obtain ⟨kl,kh⟩:=ready.length
  let a:=s.put 33 key.descriptor
  let b:=a.put 0 key.vector
  let c:=b.put 1 key.slices.length
  let e:=c.put 2 0
  let f:=e.put 3 keep
  let d:=f.put 4 dst
  have cfgTable := stored (R:=R) s 24 table gReg glo (by omega) tabReg (by omega)
  have cfgId := stored (R:=R) s 20 id gReg glo (by omega) idReg (by omega)
  have first : BEval R (.set 33 pick) s 1 a :=
    putValue (loadVal (addVal cfgTable cfgId) (by omega) ready.keyRef (by omega))
  have readVec : a.mem (key.descriptor+0)=key.vector := by
    simpa [a,Key.words,NatState.put,Function.update_of_ne (by omega : key.descriptor≠33)] using
      ready.keyWords 0 (by change 0 < 3;decide)
  have vecArg := loadVal (addVal (regVal (R:=R) a 33 key.descriptor (by decide)
    (by simp [a,NatState.put]) (by omega)) (literal a (by omega : 0 < R))) (by omega) readVec (by omega)
  have second : BEval R (.set 0 (NativeCatalogSliceTask.member 33 0)) a 1 b := putValue vecArg
  have readCount : b.mem (key.descriptor+1)=key.slices.length := by
    simpa [a,b,Key.words,NatState.put,Function.update_of_ne (by omega : key.descriptor+1≠33),
      Function.update_of_ne (by omega : key.descriptor+1≠0)] using ready.keyWords 1 (by change 1 < 3;decide)
  have countArg := loadVal (addVal (regVal (R:=R) b 33 key.descriptor (by decide)
    (by simp [a,b,NatState.put]) (by omega)) (literal b (by omega : 1 < R))) (by omega) readCount (by omega)
  have third : BEval R (.set 1 (NativeCatalogSliceTask.member 33 1)) b 1 c := putValue countArg
  have fourth : BEval R (.set 2 0) c 1 e := .set (by change 0 < R;omega)
  have kE : e.mem (g+22)=keep := by
    simpa [e,c,b,a,NatState.put,Function.update_of_ne (by omega : g+22≠0),Function.update_of_ne (by omega : g+22≠1),
      Function.update_of_ne (by omega : g+22≠2),Function.update_of_ne (by omega : g+22≠33)] using kReg
  have fifth : BEval R (.set 3 (value 22)) e 1 f := putValue (stored e 22 keep gReg glo (by omega) kE (by omega))
  have last : BEval R (.set 4 (reg 10)) f 1 d := putValue (regVal f 10 dst (by decide) dstReg (by omega))
  refine ⟨d,.seq first (.seq second (.seq third (.seq fourth (.seq fifth (.seq last (.skip _)))))),
    by simp [d,f,e,c,b,NatState.put],by simp [d,f,e,c,NatState.put],by simp [d,f,e,NatState.put],
    by simp [d,f,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j low no
  simp [d,f,e,c,b,a,NatState.put,Function.update_of_ne no,Function.update_of_ne (by omega : j≠0),
    Function.update_of_ne (by omega : j≠1),Function.update_of_ne (by omega : j≠2),
    Function.update_of_ne (by omega : j≠3),Function.update_of_ne (by omega : j≠4)]

private theorem bindResult {R n : ℕ} (s : NatState) (sr : s.mem 7=n) (fit : n < R) :
    ∃ u,BEval R bind s 2 u ∧ u.mem 12=n ∧ u.mem 15=0 ∧ u.input=s.input ∧ u.output=s.output ∧
      ∀j,j≠12 → j≠15 → u.mem j=s.mem j := by
  let t:=s.put 12 n
  let u:=t.put 15 0
  have first : BEval R (.set 12 (reg 7)) s 1 t := putValue (regVal s 7 n (by decide) sr fit)
  have second : BEval R (.set 15 0) t 1 u := .set (by change 0 < R;omega)
  refine ⟨u,.seq first (.seq second (.skip _)),by simp [u,t,NatState.put],by simp [u,NatState.put],rfl,rfl,?_⟩
  intro j u_ v
  simp [u,t,NatState.put,Function.update_of_ne u_,Function.update_of_ne v]

theorem solution : NativeRetainedMajorityRow.Spec := by
  constructor
  · intro back R g table id keep dst row link key s ready xs ref
    obtain ⟨vLo,vHi,dLo,dHi⟩:=ready.vector
    obtain ⟨fitKeep,wordFit⟩:=ready.length
    obtain ⟨loR,hiR,loL,hiL⟩:=ready.publish
    obtain ⟨srcSep,rowSep,linkSep,vecSep⟩:=ready.disjoint
    obtain ⟨_,_,_,_,p10,p14,p16⟩:=ready.registers
    obtain ⟨u,prep,u0,u1,u2,u3,u4,ip,ot,preserve⟩:=configure ready
    have oldRows : wordsAt u.mem key.vector (data key.slices) := by
      intro j jb
      exact (preserve _ (by omega) (by omega)).trans (ready.stored j jb)
    have model : NativeCatalogSliceWindow.Input back R key.vector dst 0 keep key.slices u :=
      ⟨vLo,vHi,dLo,dHi,srcSep,⟨by omega,by omega⟩,ready.extentFit,oldRows,ready.fields,u0,u1,u2,u3,u4⟩
    obtain ⟨i,v,ib,clipped,pop,count,vi,vo,frame⟩:=native_materialize_catalog_slice_window.2.1
      back R key.vector dst 0 keep key.slices u model
    have sem:=native_materialize_catalog_slice_window.1 back key.slices 0 keep (by omega)
      (fun x mem=>(ready.fields x mem).1)
    have size : xs.length ≤ key.slices.length := sem.2.1
    have textEq : ref.key.text back=(key.text back).take keep := by
      change spell back xs=(spell back key.slices).take keep
      simpa [xs] using sem.1
    have lengthEq : (ref.key.text back).length=keep := by
      rw [textEq,List.length_take,Nat.min_eq_left fitKeep]
    have ext : extent xs=keep := by
      calc
        _ = (spell back xs).length := (spellLength back xs sem.2.2).symm
        _ = keep := lengthEq
    have fromStart (j : ℕ) (jLow : 5 ≤ j) (jHi : j < 128) (neq : j≠33) (next : j∉NativeCatalogSliceWindow.scratch) :
        v.mem j=s.mem j := (frame j next (Or.inl (by omega))).trans (preserve j jLow neq)
    obtain ⟨w,start,w12,w15,wi,wo,hold⟩:=bindResult v count (by change xs.length < R;omega)
    have new : NativePublishErrataPayload.Input back R row link dst 0 xs w := by
      refine ⟨dLo,by omega,loR,hiR,loL,hiL,by omega,⟨by omega,linkSep,by omega⟩,
        by rw [ext];omega,sem.2.2,?_,?_⟩
      · intro j jb
        exact (hold _ (by omega) (by omega)).trans (pop j jb)
      · exact ⟨(hold 10 (by decide) (by decide)).trans ((fromStart 10 (by decide) (by decide) (by decide) (by decide)).trans p10),
          w12,(hold 14 (by decide) (by decide)).trans ((fromStart 14 (by decide) (by decide) (by decide) (by decide)).trans p14),
          w15,(hold 16 (by decide) (by decide)).trans ((fromStart 16 (by decide) (by decide) (by decide) (by decide)).trans p16)⟩
    obtain ⟨d,pub,desc,atLink,vec,di,doo,done⟩:=native_publish_errata_payload.1 back R row link dst 0 xs w new
    refine ⟨6+(i+(2+(3*xs.length+8))),d,by omega,.seq prep (.seq clipped (.seq start pub)),
      textEq,lengthEq,desc,atLink,vec,sem.2.2,di.trans (wi.trans (vi.trans ip)),doo.trans (wo.trans (vo.trans ot)),?_⟩
    intro j ns no rowOff dstOff
    have neq (k : ℕ) (h : k∈scratch) : j≠k := fun eq=>ns (eq ▸ h)
    have low : 5 ≤ j := by by_contra h;interval_cases j <;> exact ns (by decide)
    have good : j∉NativeCatalogSliceWindow.scratch := fun h=>ns (Finset.mem_union.mpr (Or.inr h))
    exact (done j (neq 17 (by decide)) (neq 18 (by decide)) no rowOff).trans
      ((hold j (neq 12 (by decide)) (neq 15 (by decide))).trans
        ((frame j good dstOff).trans (preserve j low (neq 33 (by decide)))))
  · intro back
    have load : prepare.room := by dsimp [prepare,pick,value,slot,NativeCatalogSliceTask.member,cmds,Cmd.room,Expr.need];decide
    have finish : NativeRetainedMajorityRow.bind.room := by dsimp [NativeRetainedMajorityRow.bind,cmds,Cmd.room,Expr.need];decide
    exact ⟨load,native_materialize_catalog_slice_window.2.2 back,finish,native_publish_errata_payload.2⟩
