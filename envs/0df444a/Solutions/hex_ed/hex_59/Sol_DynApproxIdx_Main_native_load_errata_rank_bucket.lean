-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_errata_rank_bucket
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:01:08.519439+00:00
-- url     : https://prove2.me/submissions/07df0fa0-74e3-4439-8c69-598d60aab948

import Definitions.hex_ad.hex_2f.Def_DynApproxIdx_Main_NativeErrataBucketInput
import Theorems.hex_69.hex_e7.Thm_DynApproxIdx_Main_native_split_errata_buckets_by_weight

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataBucketInput DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.WeightedGroups (Item mass)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataWeightSplit (prefixWeight)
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


private theorem totalMass (xs : List Item) (i : ℕ) : mass (xs.take i) ≤ mass xs := by
  have eq : mass (xs.take i++xs.drop i)=mass (xs.take i)+mass (xs.drop i) := by
    simp [mass]
  rw [List.take_append_drop] at eq
  omega

private theorem getGroup (ids : List ℕ) (off width : ℕ) (m : ℕ→ℕ) (bank : ℕ)
    (present : wordsAt m bank ids) :
    wordsAt m (bank+off) ((ids.drop off).take width) := by
  intro j hj
  let group:=(ids.drop off).take width
  have eq : ids[off+j]?=some group[j] := by
    have q := List.getElem?_eq_getElem hj
    have inside : j < width := by simp at hj;omega
    rw [List.getElem?_take_of_lt inside,List.getElem?_drop] at q
    exact q
  have ix:=(List.getElem?_eq_some_iff.mp eq).choose
  have word:=(List.getElem?_eq_some_iff.mp eq).choose_spec
  have saved := present (off+j) ix
  rw [getElem!_pos ids (off+j) ix,word,←getElem!_pos group j hj] at saved
  simpa [Nat.add_assoc] using saved

theorem solution : NativeErrataBucketInput.Spec := by
  constructor
  · intro R table start bank i bs ids s ready entry off group
    have iOk:=ready.range
    have top:=ready.tableHi
    have lo:=ready.tableLo
    have blo:=ready.bankLo
    have bHi:=ready.bankHi
    have endHi:=ready.endFit
    have lengthEq:=ready.massEq
    obtain ⟨tab,idx,pName,rBank⟩:=ready.regs
    obtain ⟨kWord,atStart,wWord,step⟩:=native_split_errata_buckets_by_weight.2.2.2
      s.mem table start bs i iOk ready.rows
    have rawEq : entry=bs[i] := getElem!_pos bs i iOk
    rw [←rawEq] at kWord wWord step
    change start+mass (bs.take (i+1))=start+off+entry.2 at step
    have massBound:=totalMass bs (i+1)
    have limit : off+entry.2 ≤ ids.length := by omega
    have count : group.length=entry.2 := by
      change ((ids.drop off).take entry.2).length=_
      simp only [List.length_take,List.length_drop]
      omega
    have kFit : entry.1 < R := by rw [rawEq];exact ready.keys _ (List.getElem_mem iOk)
    let p:=table+3*i
    let a:=s.put 19 p
    let b:=a.put 11 entry.1
    let c:=b.put 9 entry.2
    let d:=c.put 8 (bank+off)
    have rp : val R s recordPtr p := addVal (regVal s 40 table (by decide) tab (by omega)) (by
      have j:=regVal (R:=R) s 41 i (by decide) idx (by omega)
      refine ⟨?_,by change 3 < R;omega,j.2⟩
      change 3*s.mem 41=3*i
      rw [idx])
    have read (u : NatState) (pIn : u.mem 19=p) (j : ℕ) (jb : j < 3) (v : ℕ)
        (old : u.mem (p+j)=v) (fit : v < R) : val R u (field j) v :=
      loadVal (addVal (regVal u 19 p (by decide) pIn (by dsimp [p];omega)) (literal u (by omega)))
        (by dsimp [p];omega) old fit
    have Rpk : BEval R (.set 19 recordPtr) s 1 a := putValue rp
    have rdKey : val R a (field 0) entry.1 := by
      apply read a (by simp [a,NatState.put]) 0 (by decide) _ _ kFit
      simpa [a,p,NatState.put,Function.update_of_ne (by omega : table+3*i≠19)] using kWord
    have codeKey : BEval R (.set 11 (field 0)) a 1 b := putValue rdKey
    have rdSize : val R b (field 2) entry.2 := by
      apply read b (by simp [b,a,NatState.put]) 2 (by decide) _ _ (by omega)
      simpa [b,a,p,NatState.put,Function.update_of_ne (by omega : table+3*i+2≠19),
        Function.update_of_ne (by omega : table+3*i+2≠11)] using wWord
    have codeSize : BEval R (.set 9 (field 2)) b 1 c := putValue rdSize
    have rdStart : val R c (field 1) (start+off) := by
      apply read c (by simp [c,b,a,NatState.put]) 1 (by decide) _ _ (by omega)
      simpa [p,c,b,a,NatState.put,prefixWeight,off,Function.update_of_ne (by omega : table+3*i+1≠19),
        Function.update_of_ne (by omega : table+3*i+1≠11),Function.update_of_ne (by omega : table+3*i+1≠9)] using atStart
    have offset : val R c (field 1-reg 42) off := by
      have startRead:=regVal (R:=R) c 42 start (by decide) pName (by omega)
      refine ⟨?_,rdStart.2,startRead.2⟩
      change (field 1).eval c.mem-(reg 42).eval c.mem=off
      rw [rdStart.1,startRead.1,Nat.add_sub_cancel_left]
    have codeBank : BEval R (.set 8 (reg 43+(field 1-reg 42))) c 1 d :=
      putValue (addVal (regVal c 43 bank (by decide) rBank (by omega)) offset)
    have frame (j : ℕ) (no : j∉scratch) : d.mem j=s.mem j := by
      have neq (k : ℕ) (h : k∈scratch) : j≠k := fun eq=>no (eq ▸ h)
      simp [d,c,b,a,NatState.put,Function.update_of_ne (neq 8 (by decide)),Function.update_of_ne (neq 9 (by decide)),
        Function.update_of_ne (neq 11 (by decide)),Function.update_of_ne (neq 19 (by decide))]
    refine ⟨d,.seq Rpk (.seq codeKey (.seq codeSize (.seq codeBank (.skip _)))),
      by simp [d,c,b,NatState.put],by simp [d,c,NatState.put,count],by simp [d,NatState.put],?_,count,rfl,rfl,frame⟩
    intro j hj
    have safe : bank+off+j∉scratch := by simp [scratch];omega
    exact (frame _ safe).trans (getGroup ids off entry.2 s.mem bank ready.ranks j hj)
  · dsimp [program,recordPtr,field,cmds,Cmd.room,Expr.need]
    decide
