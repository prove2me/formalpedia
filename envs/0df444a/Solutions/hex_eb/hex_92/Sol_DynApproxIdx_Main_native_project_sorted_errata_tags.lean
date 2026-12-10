-- Prove2me | solution 1 for DynApproxIdx.Main.native_project_sorted_errata_tags
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:37:07.998427+00:00
-- url     : https://prove2.me/submissions/15cc53c3-b158-495c-bd38-2a8bbcf984fd

import Definitions.hex_80.hex_a4.Def_DynApproxIdx_Main_NativeTagProjection
open DynApproxIdx.Main DynApproxIdx.Main.NativeTagProjection DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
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


private theorem loadedVal {R s e addr word} (loc : val R s e addr) (high : 128 ≤ addr)
    (read : s.mem addr=word) (fit : word < R) : val R s (.load e) word := by
  refine ⟨?_,loc.2,?_,?_⟩
  · change s.mem (e.eval s.mem)=word
    rw [loc.1,read]
  · rw [loc.1]
    exact Or.inr high
  · rw [loc.1,read]
    exact fit

private def Frame (dest n : ℕ) (s d : NatState) : Prop :=
  ∀j,j≠62 → (j < dest ∨ dest+n ≤ j) → d.mem j=s.mem j

private theorem updateFrame {dest n x} (s : NatState) (value : ℕ) (cond : x=62 ∨ dest ≤ x ∧ x < dest+n) :
    Frame dest n s (s.put x value) := by
  intro j no range
  have neq : j≠x := by
    rintro rfl
    rcases cond with eq | ⟨lo,hi⟩
    · exact no eq
    · omega
  exact Function.update_of_ne neq _ _

private theorem carry {R a b dest tags ids s d} (arg : Input R a b dest tags ids s) (f : Frame dest ids.length s d) :
    Input R a b dest tags ids d := by
  have low:=arg.destLow
  refine ⟨arg.tagLow,arg.idLow,low,arg.tagHigh,arg.idHigh,arg.destHigh,arg.tagSep,arg.idSep,arg.range,arg.tagFit,?_,?_,
    (f 16 (by decide) (Or.inl (by omega))).trans arg.tagReg,
    (f 17 (by decide) (Or.inl (by omega))).trans arg.idReg,
    (f 18 (by decide) (Or.inl (by omega))).trans arg.destReg,
    (f 1 (by decide) (Or.inl (by omega))).trans arg.countReg⟩
  · intro j hij
    have low:=arg.tagLow
    have sep : a+j < dest ∨ dest+ids.length ≤ a+j := by have := arg.tagSep;omega
    exact (f _ (by omega) sep).trans (arg.tagWords j hij)
  · intro j hij
    have low:=arg.idLow
    have sep : b+j < dest ∨ dest+ids.length ≤ b+j := by have := arg.idSep;omega
    exact (f _ (by omega) sep).trans (arg.idWords j hij)

private theorem addVal {R s e f a b} (l : val R s e a) (r : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,l.2,r.2⟩
  change e.eval s.mem+f.eval s.mem=a+b
  rw [l.1,r.1]

private theorem scan {R a b dest tags ids}
    (fuel i : ℕ) (s : NatState) (ready : Input R a b dest tags ids s) (left : i+fuel=ids.length)
    (idx : s.mem 62=i) (written : ∀j,j < i → s.mem (dest+j)=(values tags ids)[j]!) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*fuel+1 ∧ BEval R NativeTagProjection.loop s cost d ∧
      wordsAt d.mem dest (values tags ids) ∧ d.mem 62=ids.length ∧ d.input=s.input ∧ d.output=s.output ∧ Frame dest ids.length s d := by
  have hi:=ready.idHigh
  have ah:=ready.tagHigh
  have dh:=ready.destHigh
  have lo:=ready.destLow
  induction fuel generalizing i s with
  | zero =>
    have iN : i=ids.length := by omega
    have vv := regVal (R:=R) s 62 i (by decide) idx (by omega)
    have limit := regVal (R:=R) s 1 ids.length (by decide) ready.countReg (by omega)
    have stop : BEval R NativeTagProjection.loop s 1 s := .stop ⟨vv.2,limit.2⟩ (by rw [vv.1,limit.1,iN])
    exact ⟨1,s,by simp,stop,by simpa [iN,wordsAt,values] using written,idx.trans iN,rfl,rfl,fun _ _ _=>rfl⟩
  | succ f ih =>
    have live : i < ids.length := by omega
    let j:=ids[i]
    have member : j∈ids := List.getElem_mem live
    have jFit : j < tags.length := ready.range j member
    let symbol:=tags[j]
    have fit : symbol < R := ready.tagFit symbol (List.getElem_mem jFit)
    have limit := regVal (R:=R) s 1 ids.length (by decide) ready.countReg (by omega)
    have vv := regVal (R:=R) s 62 i (by decide) idx (by omega)
    have ar := regVal (R:=R) s 16 a (by decide) ready.tagReg (by omega)
    have br := regVal (R:=R) s 17 b (by decide) ready.idReg (by omega)
    have dr := regVal (R:=R) s 18 dest (by decide) ready.destReg (by omega)
    have word : val R s source j := loadedVal (addVal br vv) (by have := ready.idLow;omega)
      (by simpa [j,getElem!_pos ids i live] using ready.idWords i live) (by omega)
    have symbolRead : val R s key symbol := loadedVal (addVal ar word) (by have := ready.tagLow;omega)
      (by simpa [symbol,getElem!_pos tags j jFit] using ready.tagWords j jFit) fit
    have loc := addVal dr vv
    have ext : Outside 64 ((reg 18+reg 62:Expr).eval s.mem) := by rw [loc.1];exact Or.inr (by omega)
    let u:=s.put (dest+i) symbol
    have store : BEval R record s 1 u := by
      change BEval R (Cmd.store (reg 18+reg 62) key) s 1 (s.put (dest+i) symbol)
      rw [←loc.1,←symbolRead.1]
      exact .store loc.2 ext symbolRead.2
    have before : u.mem 62=i := (Function.update_of_ne (by omega : 62≠dest+i) _ _).trans idx
    let v:=u.put 62 (i+1)
    have step : BEval R (incr 62) u 1 v := by
      apply putValue
      refine ⟨?_,(regVal (R:=R) u 62 i (by decide) before (by omega)).2,by change 1 < R;omega⟩
      change u.mem 62+1=i+1
      rw [before]
    have au : Frame dest ids.length s u := updateFrame s symbol (Or.inr ⟨by omega,by omega⟩)
    have av : Frame dest ids.length u v := updateFrame u (i+1) (Or.inl rfl)
    have aFrame : Frame dest ids.length s v := fun j ne rg=>(av j ne rg).trans (au j ne rg)
    have added : ∀j,j < i+1 → v.mem (dest+j)=(values tags ids)[j]! := by
      intro r before
      have neq : dest+r≠62 := by omega
      have vv : v.mem (dest+r)=u.mem (dest+r) := Function.update_of_ne neq _ _
      by_cases last : r=i
      · subst r
        have rFit : i < (values tags ids).length := by simpa [values] using live
        have expected : (values tags ids)[i]! = symbol := by
          have atI : (values tags ids)[i]?=some (tags[j]!) := by
            simp only [values,List.getElem?_map,List.getElem?_eq_getElem live,Option.map_some]
            rfl
          have got : (values tags ids)[i]=tags[j]! := (List.getElem?_eq_some_iff.mp atI).choose_spec
          rw [getElem!_pos (values tags ids) i rFit,got,getElem!_pos tags j jFit]
        rw [vv,expected]
        simp [u,NatState.put]
      · have preserve : u.mem (dest+r)=s.mem (dest+r) := Function.update_of_ne (by omega : dest+r≠dest+i) _ _
        exact vv.trans (preserve.trans (written r (by omega)))
    obtain ⟨n,d,nb,tail,pop,keyPos,ip,ot,preserve⟩:=ih (i+1) v (carry ready aFrame) (by omega) (by simp [v,NatState.put]) added
    have run : BEval R NativeTagProjection.step s 2 v := .seq store step
    exact ⟨1+2+n,d,by omega,.more ⟨vv.2,limit.2⟩ (by rw [vv.1,limit.1];exact live) run tail,pop,keyPos,ip,ot,
      fun j ne rg=>(preserve j ne rg).trans (aFrame j ne rg)⟩

theorem solution : NativeTagProjection.Spec := by
  constructor
  · intro R a b dest tags ids s input
    let u:=s.put 62 0
    have start : BEval R (.set 62 0) s 1 u := .set (by change 0 < R;have := input.destHigh;omega)
    have frame : Frame dest ids.length s u := updateFrame s 0 (Or.inl rfl)
    obtain ⟨k,d,bound,rest,pop,idx,ip,ot,keep⟩:=scan ids.length 0 u (carry input frame) (by omega) (by simp [u,NatState.put]) (by omega)
    have complete : Frame dest ids.length s d := fun j ne rg=>(keep j ne rg).trans (frame j ne rg)
    exact ⟨1+k,d,by omega,.seq start rest,pop,idx,ip,ot,carry input complete,complete⟩
  · dsimp [program,loop,step,record,key,source,incr,Cmd.room,Expr.need]
    decide
