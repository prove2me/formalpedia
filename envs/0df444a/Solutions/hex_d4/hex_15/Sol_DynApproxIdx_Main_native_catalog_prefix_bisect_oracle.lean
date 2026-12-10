-- Prove2me | solution 1 for DynApproxIdx.Main.native_catalog_prefix_bisect_oracle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:39:53.321232+00:00
-- url     : https://prove2.me/submissions/a5ab83f6-f156-4d9e-8f5c-65077e80a0b3

import Definitions.hex_a4.hex_c8.Def_DynApproxIdx_Main_NativeLexPrefixBisect
import Theorems.hex_68.hex_cf.Thm_DynApproxIdx_Main_native_compare_catalog_prefix

open DynApproxIdx.Main DynApproxIdx.Main.NativeLexPrefixBisect DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRopePrefix (value put slot saved)
open DynApproxIdx.Main.NativeLexCatalogOrder (writes)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r<R) (hit : s.mem (g+r)=v) (fit : v<R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r<R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r<64) (eq : s.mem r=v) (fit : v<R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem saveSlot {R g} (s : NatState) (j r : ℕ) (lo : 128 ≤ g) (room : g+j<R)
    (base : s.mem 6=g) (small : r<64) (fit : s.mem r<R) :
    BEval R (put j (reg r)) s 1 (s.put (g+j) (s.mem r)) := by
  have addr : (slot j).eval s.mem=g+j := by change s.mem 6+j=g+j;rw [base]
  have ok : (slot j).small R s.mem := ⟨(regVal s 6 g (by decide) base (by omega)).2,by change j<R;omega⟩
  have safe : Outside 64 ((slot j).eval s.mem) := by rw [addr];exact Or.inr (by omega)
  change BEval R (.store (slot j) (reg r)) s 1 (s.put (g+j) (s.mem r))
  rw [←addr]
  exact .store ok safe (regVal s r _ small rfl fit).2

private theorem prepareRun {R g left table idx : ℕ} (s : NatState) (glo : 128 ≤ g) (fit : g+20<R)
    (base : s.mem 6=g) (l : s.mem (g+16)=left) (r : s.mem (g+17)=table) (j : s.mem 62=idx)
    (bound : table+idx<R) (lf : left<R) (lo : s.mem 60<R) (width : s.mem 61<R) :
    BEval R NativeLexPrefixBisect.prepare s 4 (staged g left (table+idx) s) := by
  let a:=s.put (g+18) (s.mem 60)
  let b:=a.put (g+19) (s.mem 61)
  let c:=b.put 60 left
  have ra : a.mem 6=g := by simpa [a,NatState.put,Function.update_of_ne (by omega : 6≠g+18)] using base
  have rb : b.mem 6=g := by simpa [b,NatState.put,Function.update_of_ne (by omega : 6≠g+19)] using ra
  have rc : c.mem 6=g := rb
  have a61 : a.mem 61=s.mem 61 := Function.update_of_ne (by omega) _ _
  have saveL : BEval R (put 18 (reg 60)) s 1 a := saveSlot s 18 60 glo (by omega) base (by decide) lo
  have saveR : BEval R (put 19 (reg 61)) a 1 b := by
    change BEval R _ a 1 (a.put (g+19) (s.mem 61))
    rw [←a61]
    exact saveSlot a 19 61 glo (by omega) ra (by decide) (a61 ▸ width)
  have getL : b.mem (g+16)=left := by
    simpa [b,a,NatState.put,Function.update_of_ne (by omega : g+16≠g+18),
      Function.update_of_ne (by omega : g+16≠g+19)] using l
  have getR : c.mem (g+17)=table := by
    simpa [c,b,a,NatState.put,Function.update_of_ne (by omega : g+17≠g+18),
      Function.update_of_ne (by omega : g+17≠g+19),Function.update_of_ne (by omega : g+17≠60)] using r
  have actual : c.mem 62=idx := by
    simpa [c,b,a,NatState.put,Function.update_of_ne (by omega : 62≠g+18),
      Function.update_of_ne (by omega : 62≠g+19)] using j
  have setL : BEval R (.set 60 (value 16)) b 1 c := putValue (stored b 16 left rb glo (by omega) getL lf)
  have get : val R c (value 17+reg 62) (table+idx) := by
    have rr:=stored c 17 table rc glo (by omega) getR (by omega : table<R)
    have ri:=regVal c 62 idx (by decide) actual (by omega : idx<R)
    refine ⟨?_,rr.2,ri.2⟩
    change (value 17).eval c.mem+c.mem 62=table+idx
    rw [rr.1,actual]
  exact .seq saveL (.seq saveR (.seq setL (.seq (putValue get) (.skip _))))

private theorem stagedMem {g left row j : ℕ} (s : NatState) (_low : 128 ≤ g) (a : j≠g+18) (b : j≠g+19)
    (c : j≠60) (d : j≠61) : (staged g left row s).mem j=s.mem j := by
  simp [staged,NatState.put,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c,Function.update_of_ne d]

private theorem savedLo {g left row : ℕ} (s : NatState) (low : 128 ≤ g) :
    (staged g left row s).mem (g+18)=s.mem 60 := by
  simp [staged,NatState.put,Function.update_of_ne (by omega : g+18≠60),Function.update_of_ne (by omega : g+18≠61)]

private theorem savedWidth {g left row : ℕ} (s : NatState) (low : 128 ≤ g) :
    (staged g left row s).mem (g+19)=s.mem 61 := by
  simp [staged,NatState.put,Function.update_of_ne (by omega : g+19≠60),Function.update_of_ne (by omega : g+19≠61)]

private theorem restoreRun {R g lo width : ℕ} (s : NatState) (low : 128 ≤ g) (room : g+20<R)
    (base : s.mem 6=g) (l : s.mem (g+18)=lo) (w : s.mem (g+19)=width) (lf : lo<R) (wf : width<R) :
    BEval R NativeLexPrefixBisect.restore s 2 ((s.put 60 lo).put 61 width) := by
  let a:=s.put 60 lo
  have saved : a.mem (g+19)=width := by simpa [a,NatState.put,Function.update_of_ne (by omega : g+19≠60)] using w
  have head : BEval R (.set 60 (value 18)) s 1 a := putValue (stored s 18 lo base low (by omega) l lf)
  have tail : BEval R (.set 61 (value 19)) a 1 (a.put 61 width) := putValue (stored a 19 width base low (by omega) saved wf)
  exact .seq head (.seq tail (.skip _))

theorem solution : NativeLexPrefixBisect.Spec := by
  constructor
  · intro back strict σ g h q left table bound depth n allowance name inv x ys I layout s invs jfit cursor
    let j:=s.mem 62
    let u:=staged g left (table+j) s
    let R:=cap σ
    let y:=ys[j]
    have atY : ys[j]?=some y := List.getElem?_eq_getElem jfit
    obtain ⟨input,view,charge⟩:=layout.decode s invs j y atY
    obtain ⟨base,atLeft,atTable,atLimit,atMode⟩:=layout.globals s invs
    have qfit : ys.length<R := by have := layout.rightFit;change _ < cap σ;omega
    have loFit : s.mem 60<R := by omega
    have widthFit : s.mem 61<R := by omega
    have fit : table+j<R := by have := layout.rightFit;exact lt_of_le_of_lt (by omega) this
    have prep := prepareRun s layout.low layout.room base atLeft atTable (rfl : s.mem 62=j) fit layout.leftFit loFit widthFit
    have uf (j : ℕ) (x₁ : j≠g+18) (x₂ : j≠g+19) (x₃ : j≠60) (x₄ : j≠61) : u.mem j=s.mem j :=
      stagedMem s layout.low x₁ x₂ x₃ x₄
    have gLow:=layout.low
    have cut : u.mem (g+14)=n := (uf _ (by omega) (by omega) (by omega) (by omega)).trans atLimit
    have mode : u.mem (g+15)=(if strict then 0 else 1) := (uf _ (by omega) (by omega) (by omega) (by omega)).trans atMode
    obtain ⟨t,v,tb,probe,flag,_,vi,vo,keep⟩:=native_compare_catalog_prefix.2.1
      back strict σ g h q left (table+j) bound depth n name inv x y u input view (by have := layout.room;omega)
      layout.keep14 layout.keep15 layout.limit cut mode
    have v6 : v.mem 6=g := (keep 6 (by decide) layout.workReg (by simp [writes];omega)).trans ((uf 6 (by omega) (by omega) (by decide) (by decide)).trans base)
    have lo : v.mem (g+18)=s.mem 60 := (keep _ (by omega) layout.keep18 (by simp [writes])).trans (savedLo s gLow)
    have wid : v.mem (g+19)=s.mem 61 := (keep _ (by omega) layout.keep19 (by simp [writes])).trans (savedWidth s gLow)
    let w:=(v.put 60 (s.mem 60)).put 61 (s.mem 61)
    have r := restoreRun v gLow layout.room v6 lo wid loFit widthFit
    have wf (j : ℕ) (h₁ : j≠60) (h₂ : j≠61) : w.mem j=v.mem j := by
      simp [w,NatState.put,Function.update_of_ne h₁,Function.update_of_ne h₂]
    have held (j : ℕ) (hj : kept g h q j) : w.mem j=s.mem j := by
      obtain ⟨preserve,extra,⟨r60,r61,_,_⟩,s18,s19⟩:=hj
      exact (wf j r60 r61).trans ((keep j (by
        intro eq
        subst j
        exact preserve.1 (by decide)) preserve extra).trans (uf j s18 s19 r60 r61))
    refine ⟨4+(t+2),w,.seq prep (.seq probe r),by omega,layout.frame s w invs held,?_,?_,vi,vo,held⟩
    · change w.mem 22=(if test back strict x ys n j then 1 else 0)
      rw [wf 22 (by decide) (by decide),flag]
      simp [test,atY]
    · intro p low hi
      have cases : p=60 ∨ p=61 ∨ p=62 ∨ p=63 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · simp [w,NatState.put]
      · simp [w,NatState.put]
      · exact (wf 62 (by decide) (by decide)).trans ((keep 62 (by decide) layout.rankReg (by simp [writes];omega)).trans
          (uf 62 (by omega) (by omega) (by decide) (by decide)))
      · exact (wf 63 (by decide) (by decide)).trans ((keep 63 (by decide) layout.halfReg (by simp [writes];omega)).trans
          (uf 63 (by omega) (by omega) (by decide) (by decide)))
  · intro back
    have middle := native_compare_catalog_prefix.2.2 back
    have prep : NativeLexPrefixBisect.prepare.room := by
      dsimp [NativeLexPrefixBisect.prepare,cmds,value,NativeRopePrefix.put,slot,Cmd.room,Expr.need]
      decide
    have restore : NativeLexPrefixBisect.restore.room := by
      dsimp [NativeLexPrefixBisect.restore,cmds,value,slot,Cmd.room,Expr.need]
      decide
    have cmp : (NativeLexPrefixBisect.compare back).room := ⟨prep,middle,restore⟩
    refine ⟨cmp,?_⟩
    repeat' first | exact cmp | apply And.intro | exact True.intro | decide
