-- Prove2me | solution 1 for DynApproxIdx.Main.native_filter_exhausted_errata_tail_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:11.167609+00:00
-- url     : https://prove2.me/submissions/bbdac3b3-04a3-4b5b-8f92-a1690744eca5

import Definitions.hex_de.hex_bf.Def_DynApproxIdx_Main_NativeErrataTailFilter
import Theorems.hex_16.hex_14.Thm_DynApproxIdx_Main_native_materialize_errata_suffix_row
import Theorems.hex_e8.hex_1e.Thm_DynApproxIdx_Main_native_construct_errata_catalog_entry
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTailFilter DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (prepare prepared rowAt vectorAt Layout makeEntry)
open DynApproxIdx.Main.NativeErrataPayload (Form pieces tasks material)
open DynApproxIdx.Main.NativeCatalogSliceBatch (Task capacity Live result)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data window extent spell)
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


theorem solution : NativeErrataTailFilter.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro back R table rows links vectors stride ref x s input
    have coords:=input.layout
    have room:=input.address
    have fit:=input.lengthFit
    have read : val R s (NativeCatalogSliceTask.member 33 2) (x.key.text back).length :=
      loadVal (addVal (regVal s 33 _ (by decide) input.pointer (by omega)) (literal s (by omega : 2 < R)))
        (by omega) input.lengthAt fit
    have zero : val R s 0 0 := literal s (by omega : 0 < R)
    by_cases empty : x.key.text back=[]
    · have choose : (recipe back).forms x=[] := by simp [recipe,empty]
      have test : (NativeCatalogSliceTask.member 33 2).eval s.mem ≤ (0 : Expr).eval s.mem := by
        rw [read.1,empty,zero.1];simp
      let v:=s.put 36 0
      have write : BEval R (NativeErrataDivergenceEntries.emit back 0 []) s 1 v := .set zero.2
      have run : BEval R (program back) s (1+1) v := .no ⟨zero.2,read.2⟩ test write
      refine ⟨2,v,?_,run,?_,?_,rfl,rfl,?_⟩
      · rw [choose];simp
      · rw [choose];simp [v,NatState.put]
      · intro i f look
        rw [choose] at look
        simp at look
      · intro j no b l w t
        have neq : j≠36 := fun h=>no (h ▸ (by decide : 36∈NativeErrataDivergenceEntries.scratch))
        simp [v,NatState.put,Function.update_of_ne neq]
    · have choose : (recipe back).forms x=[.tail] := by simp [recipe,empty]
      have test : (0 : Expr).eval s.mem < (NativeCatalogSliceTask.member 33 2).eval s.mem := by
        rw [zero.1,read.1]
        exact List.length_pos_iff.mpr empty
      let mode : Form := .tail
      let state:=prepared rows links vectors stride 0 s
      let ps:=tasks back ref x.key 0 (pieces mode)
      obtain ⟨allot,ready⟩:=input.construct empty
      change 6*capacity ps ≤ stride at allot
      have enough := coords.high
      obtain ⟨prep,keep⟩:=slotPrep 0 s coords (by decide)
      obtain ⟨k,u,kb,run,row,link,vec,ip,ot,preserve⟩:=native_construct_errata_catalog_entry.1
        back R table vectors 0 rows links ref x mode state ready
      let v:=u.put 36 1
      have writeCount : BEval R (.set 36 1) u 1 v := .set (by change 1 < R;omega)
      have emit : BEval R (NativeErrataDivergenceEntries.emit back 0 [.tail]) s (3+(k+1)) v := .seq prep (.seq run writeCount)
      have full : BEval R (recipe back).program s (1+(3+(k+1))) v := .yes ⟨zero.2,read.2⟩ test emit
      have geometry : 6*(material back ref x.key 0 mode).length ≤ stride :=
        (Nat.mul_le_mul_left 6 (outStats ps (fun t mem=>(ready.build.sources t mem).1)).1).trans allot
      have width : (pieces mode).length=1 := rfl
      change k ≤ 18*capacity ps+16*(pieces mode).length+13 at kb
      refine ⟨1+(3+(k+1)),v,?_,full,by simp [v,choose,NatState.put],?_,ip,ot,?_⟩
      · rw [choose]
        change 1+(3+(k+1)) ≤ (18*stride+64)*1+4
        omega
      · intro i f look
        rw [choose] at look
        have index : i=0 := by
          have inRange := (List.getElem?_eq_some_iff.mp look).choose
          change i < 1 at inRange
          omega
        subst i
        have select : some mode=some f := look
        cases Option.some.inj select
        let e:=makeEntry back ref x 0 rows vectors stride 0 mode
        have high (j : ℕ) (h : 128 ≤ j) : v.mem j=u.mem j := by
          simp [v,NatState.put,Function.update_of_ne (by omega : j≠36)]
        obtain ⟨rLo,lLo,vLo⟩:=coords.low
        change (v.mem (links+0)=e.key.descriptor ∧ _ ∧ _) ∧ 6*(material back ref x.key 0 mode).length ≤ stride
        refine ⟨⟨?_,?_,?_⟩,geometry⟩
        · change v.mem links=rows
          exact (high _ lLo).trans link
        · intro j jb
          change v.mem (rows+j)=(e.descriptor back)[j]!
          exact (high _ (by omega)).trans (row j jb)
        · intro j jb
          change v.mem (vectors+j)=(data e.key.slices)[j]!
          exact (high _ (by omega)).trans (vec j jb)
      · intro j no b l w t
        have neq (p : ℕ) (h : p∈NativeErrataDivergenceEntries.scratch) : j≠p := fun eq=>no (eq ▸ h)
        have under : j∉NativeConstructErrataEntry.scratch := by intro h;exact no (by simp [NativeErrataDivergenceEntries.scratch,h])
        have keepV := keep j (neq 10 (by decide)) (neq 14 (by decide)) (neq 16 (by decide))
        have vecAway : j < vectors ∨ vectors+6*capacity ps ≤ j := by omega
        exact (by simp [v,NatState.put,Function.update_of_ne (neq 36 (by decide))] : v.mem j=u.mem j).trans
          ((preserve j under (by omega) (by omega) (by omega) vecAway).trans keepV)
  · intro back ref db valid
    induction db with
    | nil => rfl
    | cons x xs ih =>
      have head:=valid x (by simp)
      have rest:=ih (fun y hy=>valid y (List.mem_cons_of_mem _ hy))
      have spelling:=native_materialize_errata_suffix_row.2.1 back true ref x 0 head
      change spell back (material back ref x.key 0 .tail)=(x.key.text back).drop 1 at spelling
      cases eq : x.key.text back with
      | nil =>
        simpa [semanticRows,NativeErrataPackedGroup.contents,recipe,BatchedErrata.transform,BatchedErrata.tails,eq] using rest
      | cons a w =>
        rw [eq] at spelling
        simpa [semanticRows,NativeErrataPackedGroup.contents,recipe,BatchedErrata.transform,BatchedErrata.tails,eq,spelling] using
          congrArg (List.cons (x.owner,w)) rest
  · intro back
    have body:=native_materialize_errata_suffix_row.2.2 back true 0
    change (NativeErrataDivergenceEntries.emit back 0 [.tail]).room at body
    exact ⟨by decide,body,by dsimp [NativeErrataDivergenceEntries.emit,Cmd.room,Expr.need]; decide⟩
