-- Prove2me | solution 1 for DynApproxIdx.Main.native_emit_errata_divergence_entries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:39.792608+00:00
-- url     : https://prove2.me/submissions/bff1bff2-578b-47e1-bb32-5c25c2272450

import Definitions.hex_1a.hex_49.Def_DynApproxIdx_Main_NativeErrataDivergenceEntries
import Theorems.hex_e8.hex_1e.Thm_DynApproxIdx_Main_native_construct_errata_catalog_entry
import Theorems.hex_f4.hex_f1.Thm_DynApproxIdx_Main_native_materialize_errata_payload
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataDivergenceEntries DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativePublishTerminalCatalog (Entry)
open DynApproxIdx.Main.NativeErrataPayload (Form pieces tasks material)
open DynApproxIdx.Main.NativeCatalogSliceBatch (Task capacity Live result)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data window extent)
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

private theorem dataLength (xs : List NativeCatalogSlice.Slice) : (data xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [data,NativeCatalogSlice.words] at ih ⊢
    omega

private theorem slotPrep {R rows links vectors stride : ℕ} (i : ℕ) (s : NatState)
    (g : Layout R rows links vectors stride s) (ib : i < 3) :
    BEval R (prepare i) s 3 (prepared rows links vectors stride i s) ∧
      ∀ j,j≠10 → j≠14 → j≠16 → (prepared rows links vectors stride i s).mem j=s.mem j := by
  obtain ⟨r,l,v,w⟩:=g.registers
  obtain ⟨rh,lh,vh,sh⟩:=g.high
  let a:=s.put 14 (rowAt rows i)
  let b:=a.put 16 (links+i)
  let d:=b.put 10 (vectorAt vectors stride i)
  have first : BEval R (.set 14 (reg 41+Expr.lit (4*i))) s 1 a :=
    putValue (addVal (regVal s 41 rows (by decide) r (by omega)) (literal s (by omega : 4*i < R)))
  have second : BEval R (.set 16 (reg 42+Expr.lit i)) a 1 b :=
    putValue (addVal (regVal a 42 links (by decide) l (by omega)) (literal a (by omega : i < R)))
  have multiple : val R b (reg 44*Expr.lit i) (stride*i) := by
    refine ⟨?_,(regVal b 44 stride (by decide) w sh).2,by change i < R;omega⟩
    change b.mem 44*i=_
    rw [show b.mem 44=stride from w]
  have third : BEval R (.set 10 (reg 43+reg 44*Expr.lit i)) b 1 d :=
    putValue (addVal (regVal b 43 vectors (by decide) v (by omega)) multiple)
  refine ⟨.seq first (.seq second (.seq third (.skip _))),?_⟩
  intro j u v w
  simp [prepared,NatState.put,Function.update_of_ne u,Function.update_of_ne v,Function.update_of_ne w]

private def TailFrame (rows links vectors stride table i : ℕ) (s d : NatState) : Prop :=
  ∀ j,j∉scratch → (j < rowAt rows i ∨ rows+12 ≤ j) → (j < links+i ∨ links+3 ≤ j) →
    (j < vectorAt vectors stride i ∨ vectors+3*stride ≤ j) → (j < table ∨ table+12 ≤ j) → d.mem j=s.mem j

private theorem tailToAll {rows links vectors stride table i s d}
    (tail : TailFrame rows links vectors stride table i s d) : Frame rows links vectors stride table s d := by
  intro j no b l v t
  exact tail j no (by unfold rowAt;omega) (by omega)
    (by unfold vectorAt;omega) t

private theorem carryLayout {R rows links vectors stride table s d}
    (layout : Layout R rows links vectors stride s) (tl : 128 ≤ table) (frame : Frame rows links vectors stride table s d) :
    Layout R rows links vectors stride d := by
  obtain ⟨a,b,c,e⟩:=layout.registers
  obtain ⟨rr,rl,rv⟩:=layout.low
  have keep (j : ℕ) (jb : j < 128) (ns : j∉scratch) :=
    frame j ns (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  exact ⟨layout.low,layout.high,layout.separate,⟨(keep 41 (by decide) (by decide)).trans a,
    (keep 42 (by decide) (by decide)).trans b,(keep 43 (by decide) (by decide)).trans c,(keep 44 (by decide) (by decide)).trans e⟩⟩

private theorem headForm {fs tail : List Form} (f : Form) (i : ℕ) (remaining : fs.drop i=f::tail) :
    fs[i]?=some f := by
  have p := congrArg (fun z : List Form=>z[0]?) remaining
  simpa [List.getElem?_drop] using p

private theorem noReg {j : ℕ} (h : 128 ≤ j) : j∉scratch := by
  simp [scratch,NativeConstructErrataEntry.scratch,NativeCatalogSliceBatch.scratch,NativeCatalogSliceWindow.scratch]
  omega

private theorem roomForms (back : Bool) (fs : List Form) (i : ℕ) : (emit back i fs).room := by
  induction fs generalizing i with
  | nil => dsimp [emit,Cmd.room,Expr.need];decide
  | cons f fs ih =>
    have prep : (prepare i).room := by dsimp [prepare,cmds,Cmd.room,Expr.need];decide
    exact ⟨prep,native_construct_errata_catalog_entry.2 back f,ih _⟩

private theorem emission {back : Bool} {R table depth rows links vectors stride : ℕ} {ref : Key} {src : Entry} {fs : List Form}
    {I : NatState→Prop} (pending : List Form) (i : ℕ) (s : NatState) (layout : Layout R rows links vectors stride s)
    (valid : I s) (left : fs.drop i=pending) (limit : i+pending.length≤3)
    (scratchSafe : 128 ≤ table ∧ (table+12 ≤ rows ∨ rows+12 ≤ table) ∧ (table+12 ≤ links ∨ links+3 ≤ table)
      ∧ (table+12 ≤ vectors ∨ vectors+3*stride ≤ table))
    (stable : ∀ a d,I a → Frame rows links vectors stride table a d → I d)
    (decode : ∀ a,I a → ∀ j f,fs[j]?=some f → 6*capacity (tasks back ref src.key depth (pieces f)) ≤ stride ∧
      NativeConstructErrataEntry.Input back R table (vectorAt vectors stride j) depth
        (rowAt rows j) (links+j) ref src f (prepared rows links vectors stride j a)) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ (18*stride+64)*pending.length+1 ∧ BEval R (emit back i pending) s cost d ∧
      d.mem 36=i+pending.length ∧
      (∀ j f,pending[j]?=some f →
        let x:=makeEntry back ref src depth rows vectors stride (i+j) f
        d.mem (links+(i+j))=x.key.descriptor ∧ wordsAt d.mem x.key.descriptor (x.descriptor back) ∧
        wordsAt d.mem x.key.vector (data x.key.slices)) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧ TailFrame rows links vectors stride table i s d := by
  have ⟨rr,rl,rv⟩:=layout.low
  have ⟨rh,lh,vh,sh⟩:=layout.high
  obtain ⟨tl,tableRows,tableLinks,tableVectors⟩:=scratchSafe
  induction pending generalizing i s with
  | nil =>
    let d:=s.put 36 i
    have r : BEval R (emit back i []) s 1 d := .set (by change i < R;simp at limit;omega)
    have frame : TailFrame rows links vectors stride table i s d := by
      intro j no _ _ _ _
      have ne : j≠36 := by rintro rfl;exact no (by decide)
      simp [d,NatState.put,Function.update_of_ne ne]
    exact ⟨1,d,by simp,r,by simp [d,NatState.put],by simp,stable s d valid (tailToAll frame),rfl,rfl,frame⟩
  | cons f rest ih =>
    have hi : i < 3 := by simp at limit;omega
    let x:=makeEntry back ref src depth rows vectors stride i f
    let prep:=prepared rows links vectors stride i s
    let work:=capacity (tasks back ref src.key depth (pieces f))
    obtain ⟨size,ready⟩:=decode s valid i f (headForm f i left)
    change 6*work ≤ stride at size
    have span : 6*x.key.slices.length ≤ stride := by
      apply le_trans _ size
      apply Nat.mul_le_mul_left 6
      exact (outStats _ (fun t mem=>(ready.build.sources t mem).1)).1
    have formSize : (pieces f).length≤3 := by cases f <;> decide
    obtain ⟨prepareRun,keep⟩:=slotPrep i s layout hi
    obtain ⟨a,u,ab,one,record,link,vector,ip,ot,preserve⟩:=native_construct_errata_catalog_entry.1
      back R table (vectorAt vectors stride i) depth (rowAt rows i) (links+i) ref src f prep ready
    change wordsAt u.mem x.key.descriptor (x.descriptor back) at record
    change u.mem (links+i)=x.key.descriptor at link
    change wordsAt u.mem x.key.vector (data x.key.slices) at vector
    have curFrame : TailFrame rows links vectors stride table i s u := by
      intro j no rowOff linkOff vecOff tableOff
      have neq (k : ℕ) (kIn : k∈scratch) : j≠k := fun eq=>no (eq ▸ kIn)
      have natOff : j∉NativeConstructErrataEntry.scratch := by
        intro h
        exact no (by simp [scratch,h])
      have i1 : i+1≤3 := by omega
      have width : stride*i+stride ≤ 3*stride := by
        have cfg:=Nat.mul_le_mul_left stride i1
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm stride 3] at cfg
        exact cfg
      have rowAway : j < rowAt rows i ∨ rowAt rows i+4 ≤ j := by unfold rowAt at *;omega
      have linkAway : j≠links+i := by omega
      have vecAway : j < vectorAt vectors stride i ∨ vectorAt vectors stride i+6*work ≤ j := by
        unfold vectorAt at *
        omega
      have tabAway : j < table ∨ table+4*(pieces f).length ≤ j := by omega
      exact (preserve j natOff linkAway rowAway tabAway vecAway).trans
        (keep j (neq 10 (by decide)) (neq 14 (by decide)) (neq 16 (by decide)))
    have common := tailToAll curFrame
    have validU := stable _ _ valid common
    have geomU := carryLayout layout tl common
    have leftU : fs.drop (i+1)=rest := by rw [←List.tail_drop,left,List.tail_cons]
    have lengthU : i+1+rest.length≤3 := by simp at limit;omega
    obtain ⟨b,d,bb,run,done,entries,validD,di,doo,fd⟩:=ih (i+1) u geomU validU leftU lengthU
    have strideLe : stride*i ≤ stride*(i+1) := Nat.mul_le_mul_left stride (by omega)
    have strideEq : stride*(i+1)=stride*i+stride := by rw [Nat.mul_add,Nat.mul_one]
    have protect (p : ℕ)
        (inFirst : (rowAt rows i ≤ p ∧ p < rowAt rows i+4) ∨ p=links+i ∨
          (vectorAt vectors stride i ≤ p ∧ p < vectorAt vectors stride i+stride)) : d.mem p=u.mem p := by
      obtain ⟨rowLink,rowVec,linkVec⟩:=layout.separate
      have endOffset : stride*i+stride ≤ 3*stride := by
        rw [←strideEq,Nat.mul_comm 3 stride]
        exact Nat.mul_le_mul_left stride (by omega)
      have within : 128 ≤ p := by unfold rowAt vectorAt at inFirst;omega
      refine fd p (noReg within) ?_ ?_ ?_ ?_
      all_goals unfold rowAt vectorAt at *
      all_goals rcases inFirst with h | h | h <;> omega
    refine ⟨3+(a+b),d,?_,.seq prepareRun (.seq one run),?_,?_,validD,di.trans ip,doo.trans ot,?_⟩
    · change a ≤ 18*work+16*(pieces f).length+13 at ab
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done
    · intro j g lookup
      cases j with
      | zero =>
        change some f=some g at lookup
        cases Option.some.inj lookup
        change d.mem (links+i)=x.key.descriptor ∧ wordsAt d.mem x.key.descriptor (x.descriptor back) ∧
          wordsAt d.mem x.key.vector (data x.key.slices)
        refine ⟨(protect _ (Or.inr (Or.inl rfl))).trans link,?_,?_⟩
        · intro z hz
          change z < 4 at hz
          have reach : rowAt rows i ≤ x.key.descriptor+z ∧ x.key.descriptor+z < rowAt rows i+4 := by
            change rowAt rows i ≤ rowAt rows i+z ∧ rowAt rows i+z < rowAt rows i+4
            omega
          exact (protect _ (Or.inl reach)).trans (record z hz)
        · intro z hz
          have lengthZ : z < 6*x.key.slices.length := by simpa only [dataLength] using hz
          have reach : vectorAt vectors stride i ≤ x.key.vector+z ∧ x.key.vector+z < vectorAt vectors stride i+stride := by
            change vectorAt vectors stride i ≤ vectorAt vectors stride i+z ∧ vectorAt vectors stride i+z < vectorAt vectors stride i+stride
            omega
          exact (protect _ (Or.inr (Or.inr reach))).trans (vector z hz)
      | succ j =>
        change rest[j]?=some g at lookup
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using entries j g lookup
    · intro j no a b c e
      have rowsNext : j < rowAt rows (i+1) ∨ rows+12≤j := by unfold rowAt at *;omega
      have vecNext : j < vectorAt vectors stride (i+1) ∨ vectors+3*stride≤j := by unfold vectorAt at *;omega
      exact (fd j no rowsNext (by omega) vecNext e).trans (curFrame j no a b c e)

private theorem lookupLen {R r : ℕ} (s : NatState) (p length : ℕ) (rb : r < 64)
    (lo : 128 ≤ p) (hi : p+3 < R) (lenFit : length < R) (regIn : s.mem r=p) (lengthAt : s.mem (p+2)=length) :
    val R s (NativeCatalogSliceTask.member r 2) length :=
  loadVal (addVal (regVal s r p rb regIn (by omega)) (literal s (by omega : 2 < R)))
    (by omega) lengthAt lenFit

private theorem reachEmit {back edit : Bool} {R depth rLen kLen cost : ℕ} {s d : NatState}
    (depthVal : val R s (reg 34) depth) (rRead : val R s (NativeCatalogSliceTask.member 32 2) rLen)
    (kRead : val R s (NativeCatalogSliceTask.member 33 2) kLen)
    (mode : val R s (reg 35) (if edit then 1 else 0)) (zero : val R s 0 0)
    (body : BEval R (emit back 0 (forms edit depth rLen kLen)) s cost d) :
    ∃ tests ≤ 3,BEval R (program back) s (tests+cost) d := by
  by_cases refLive : depth < rLen
  · have top : (reg 34).eval s.mem < (NativeCatalogSliceTask.member 32 2).eval s.mem := by
      rw [depthVal.1,rRead.1]
      exact refLive
    by_cases keyLive : depth < kLen
    · have inner : (reg 34).eval s.mem < (NativeCatalogSliceTask.member 33 2).eval s.mem := by
        rw [depthVal.1,kRead.1]
        exact keyLive
      cases edit
      · have falseTest : (reg 35).eval s.mem ≤ (0 : Expr).eval s.mem := by rw [mode.1,zero.1];decide
        have use : BEval R (emit back 0 [.substitution]) s cost d := by
          simpa [forms,refLive,keyLive] using body
        have checked : BEval R (program back) s (1+(1+(1+cost))) d := .yes ⟨depthVal.2,rRead.2⟩ top (.yes ⟨depthVal.2,kRead.2⟩ inner (.no ⟨zero.2,mode.2⟩ falseTest use))
        exact ⟨3,by decide,by rw [show 3+cost=1+(1+(1+cost)) by omega];exact checked⟩
      · have trueTest : (0 : Expr).eval s.mem < (reg 35).eval s.mem := by rw [mode.1,zero.1];decide
        have use : BEval R (emit back 0 [.insertion,.deletion,.substitution]) s cost d := by
          simpa [forms,NativeErrataPayload.forms,refLive,keyLive] using body
        have checked : BEval R (program back) s (1+(1+(1+cost))) d := .yes ⟨depthVal.2,rRead.2⟩ top (.yes ⟨depthVal.2,kRead.2⟩ inner (.yes ⟨zero.2,mode.2⟩ trueTest use))
        exact ⟨3,by decide,by rw [show 3+cost=1+(1+(1+cost)) by omega];exact checked⟩
    · have inner : (NativeCatalogSliceTask.member 33 2).eval s.mem ≤ (reg 34).eval s.mem := by
        rw [depthVal.1,kRead.1]
        omega
      cases edit
      · have falseTest : (reg 35).eval s.mem ≤ (0 : Expr).eval s.mem := by rw [mode.1,zero.1];decide
        have use : BEval R (emit back 0 []) s cost d := by simpa [forms,refLive,keyLive] using body
        have checked : BEval R (program back) s (1+(1+(1+cost))) d := .yes ⟨depthVal.2,rRead.2⟩ top (.no ⟨depthVal.2,kRead.2⟩ inner (.no ⟨zero.2,mode.2⟩ falseTest use))
        exact ⟨3,by decide,by rw [show 3+cost=1+(1+(1+cost)) by omega];exact checked⟩
      · have trueTest : (0 : Expr).eval s.mem < (reg 35).eval s.mem := by rw [mode.1,zero.1];decide
        have use : BEval R (emit back 0 [.insertion]) s cost d := by simpa [forms,NativeErrataPayload.forms,refLive,keyLive] using body
        have checked : BEval R (program back) s (1+(1+(1+cost))) d := .yes ⟨depthVal.2,rRead.2⟩ top (.no ⟨depthVal.2,kRead.2⟩ inner (.yes ⟨zero.2,mode.2⟩ trueTest use))
        exact ⟨3,by decide,by rw [show 3+cost=1+(1+(1+cost)) by omega];exact checked⟩
  · have top : (NativeCatalogSliceTask.member 32 2).eval s.mem ≤ (reg 34).eval s.mem := by
      rw [depthVal.1,rRead.1]
      omega
    have use : BEval R (emit back 0 []) s cost d := by cases edit <;> simpa [forms,NativeErrataPayload.forms,refLive] using body
    exact ⟨1,by decide,.no ⟨depthVal.2,rRead.2⟩ top use⟩

private theorem formCount (edit : Bool) (d r k : ℕ) : (forms edit d r k).length ≤ 3 := by
  by_cases refOk : d < r <;> by_cases keyOk : d < k <;> cases edit <;> simp [forms,NativeErrataPayload.forms,refOk,keyOk]

private theorem physical : NativeErrataDivergenceEntries.Spec := by
  constructor
  · intro back edit R table depth rows links vectors stride ref src I s ready fs
    obtain ⟨cost,d,cb,emitRun,done,entries,valid,ip,ot,preserve⟩:=emission (back:=back) (ref:=ref) (src:=src) (fs:=fs)
      fs 0 s ready.layout ready.valid (by simp) (by simpa [fs] using formCount edit depth (ref.text back).length (src.key.text back).length)
      ready.tableSafe ready.stable ready.decode
    obtain ⟨l32,l33,l34,l35⟩:=ready.fields
    obtain ⟨lo32,hi32,len32⟩:=ready.refFit
    obtain ⟨lo33,hi33,len33⟩:=ready.srcFit
    have depthVal := regVal s 34 depth (by decide) l34 ready.depthFit
    have read32 := lookupLen s ref.descriptor (ref.text back).length (by decide : 32 < 64) lo32 hi32 len32 l32 ready.lengths.1
    have read33 := lookupLen s src.key.descriptor (src.key.text back).length (by decide : 33 < 64) lo33 hi33 len33 l33 ready.lengths.2
    have editVal := regVal (R:=R) s 35 (if edit then 1 else 0) (by decide) l35 (by split <;> omega)
    have zero : val R s 0 0 := ⟨rfl,by change 0 < R;omega⟩
    obtain ⟨extra,eb,trace⟩:=reachEmit depthVal read32 read33 editVal zero emitRun
    exact ⟨extra+cost,d,by omega,trace,by simpa using done,by simpa using entries,valid,ip,ot,tailToAll preserve⟩
  · intro back
    have top (r : ℕ) : 65+(NativeCatalogSliceTask.member r 2).need ≤ 128 := by
      dsimp [NativeCatalogSliceTask.member,Expr.need]
      decide
    refine ⟨⟨by decide,top 32⟩,⟨⟨by decide,top 33⟩,?_,?_⟩,roomForms back [] 0⟩
    · exact ⟨⟨by decide,by decide⟩,roomForms back [.insertion,.deletion,.substitution] 0,roomForms back [.substitution] 0⟩
    · exact ⟨⟨by decide,by decide⟩,roomForms back [.insertion] 0,roomForms back [] 0⟩

private theorem semantic : NativeErrataDivergenceEntries.Semantic := by
  intro back edit ref key refValid keyValid d fs
  let r:=ref.text back
  let w:=key.text back
  have full := (native_materialize_errata_payload.1 back ref key refValid keyValid).1
  change ((NativeErrataPayload.forms d r.length w.length).map (material back ref key d)).map
    (NativeCatalogSliceWindow.spell back)=ErrataDivergence.copies r w at full
  cases edit
  · have existing : SubstitutionErrata.corrected r w =
        match r.drop d,w.drop d with
        | b::_,_::ss => [w.take d++b::ss]
        | _,_ => [] := rfl
    change ((forms false d r.length w.length).map (material back ref key d)).map
      (NativeCatalogSliceWindow.spell back)=SubstitutionErrata.corrected r w
    rw [existing]
    by_cases validRef : d < r.length
    · have rPos:=List.drop_eq_getElem_cons validRef
      change r.drop d=r[d]::r.drop (d+1) at rPos
      rw [rPos]
      by_cases validKey : d < w.length
      · have wPos:=List.drop_eq_getElem_cons validKey
        change w.drop d=w[d]::w.drop (d+1) at wPos
        have copies : ErrataDivergence.copies r w =
            let u := w.take d
            match r.drop d,w.drop d with
            | b::_,a::ss => [u++b::a::ss,u++ss,u++b::ss]
            | b::_,[] => [u++[b]]
            | [],_ => [] := rfl
        rw [NativeErrataPayload.forms,if_pos validRef,if_pos validKey,copies,rPos,wPos] at full
        have actual := congrArg (fun xs : List (List ℕ)=>xs[2]?) full
        rw [forms,wPos]
        simp only [Bool.false_eq_true,if_false,if_pos (show d < r.length ∧ d < w.length from ⟨validRef,validKey⟩),List.map_cons,List.map_nil]
        exact congrArg (fun x : List ℕ=>[x]) (Option.some.inj actual)
      · rw [List.drop_eq_nil_of_le (by omega : w.length ≤ d)]
        simp [forms,validKey]
    · rw [List.drop_eq_nil_of_le (by omega : r.length ≤ d)]
      simp [forms,validRef]
  · exact full

theorem solution : NativeErrataDivergenceEntries.Semantic ∧ NativeErrataDivergenceEntries.Spec := by
  exact ⟨semantic,physical⟩
