-- Prove2me | solution 1 for DynApproxIdx.Main.native_relay_serialized_patch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:27:01.992636+00:00
-- url     : https://prove2.me/submissions/92b91c14-9333-4151-8ccb-eee2eab80f4a

import Definitions.hex_d4.hex_33.Def_DynApproxIdx_Main_NativeRelayLoadedPatch
import Theorems.hex_39.hex_16.Thm_DynApproxIdx_Main_native_next_parse_patch_relay
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController DirectoryParseRepair DualPatchFringes NativePatchWindowLoad
open OrderedNameTable NativeFragmentSplit NativeNumericFormation NativeNumericBatch NativeInternedParsePass NumericParsePass NativePatchRelay NativeRelayLoadedPatch
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private def Frozen (s d : NatState) := ∀i,128 ≤ i → d.mem i=s.mem i
private abbrev Assigns := List (ℕ×Expr×ℕ)
private def vals (a : Assigns) (s : NatState) : NatState := a.foldl (fun u x=>u.put x.1 x.2.2) s
private def ops (a : Assigns) := NativeFragmentSplit.assigns (a.map (fun x=>(x.1,x.2.1)))
private def Allowed (R : ℕ) (s : NatState) (a : Assigns) := ∀x∈a,(x.1<64) ∧ ∀d:NatState,Frozen s d →
  x.2.1.small R d.mem ∧ x.2.1.eval d.mem=x.2.2
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem evalPlan {R s} (a : Assigns) (ok : Allowed R s a) (d : NatState) (same : Frozen s d) :
    BEval R (ops a) d a.length (vals a d) := by
  induction a generalizing d with
  | nil => exact .skip _
  | cons h t ih =>
    have ⟨tiny,valid⟩:=ok h (by simp)
    have ⟨v,e⟩:=valid d same
    have put : BEval R (.set h.1 h.2.1) d 1 (d.put h.1 h.2.2) := e ▸ Executes.set v
    have tail:=ih (fun x inc=>ok x (List.mem_cons_of_mem _ inc)) (d.put h.1 h.2.2) (fun i hi=>(putEq _ _ _ _ (by omega)).trans (same i hi))
    obtain ⟨r,expr,n⟩:=h
    change BEval _ (.seq (.set r expr) (ops t)) d (t.length+1) (vals t (d.put r n))
    rw [Nat.add_comm t.length 1];exact .seq put tail
private theorem valuesKeep (a : Assigns) (s : NatState) : (vals a s).input=s.input ∧ (vals a s).output=s.output ∧
    ∀i,(∀x∈a,x.1≠i) → (vals a s).mem i=s.mem i := by
  induction a generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih =>
    have ⟨ip,ot,keep⟩:=ih (s.put h.1 h.2.2)
    exact ⟨ip,ot,fun i hi=>(keep _ (fun x hx=>hi _ (List.mem_cons_of_mem _ hx))).trans (putEq _ _ _ _ (hi _ (by simp)).symm)⟩
private theorem loaded (a : Assigns) (s : NatState) (uniq : (a.map Prod.fst).Nodup) {x} (mem : x∈a) : (vals a s).mem x.1=x.2.2 := by
  induction a generalizing s with
  | nil => cases mem
  | cons h t ih =>
    have ⟨absent,uniq'⟩:=List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with rfl|inT
    · have h:= (valuesKeep t (s.put x.1 x.2.2)).2.2 x.1 (fun z hz eq=>absent (List.mem_map.mpr ⟨z,hz,eq⟩))
      exact h.trans (by simp [NatState.put])
    · exact ih (s.put h.1 h.2.2) uniq' inT
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem relayRoom : NativePatchRelay.program.room := native_next_parse_patch_relay.1.2

private theorem atLit {R i v : ℕ} (s : NatState) (hi:128 ≤ i) (addr:i<R) (hit:s.mem i=v) (fit:v<R) : V R s (loadWord i) v :=
  ⟨⟨addr,.inr hi,hit.trans_lt fit⟩,hit⟩

private theorem idsBoth (t : Table) (rs : List Item) : NativePatchRelay.ids (NativeReplacementTree.namedRows t rs)=(pack t rs).1 := by
  induction rs generalizing t with
  | nil=>rfl
  | cons r rs ih=>
    let p:=NumericParsePass.put t r
    change p.1::NativePatchRelay.ids (NativeReplacementTree.namedRows p.2 rs)=p.1::(pack p.2 rs).1
    rw [ih]

private theorem relayLen (t : Table) (rs : List Item) : (NativeReplacementTree.namedRows t rs).length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons r rs ih=>simp [NativeReplacementTree.namedRows,ih]

theorem solution : NativeRelayLoadedPatch.Spec := by
  refine ⟨?_,?_⟩
  · intro R U src dst bits which w side t rs L L' syms s ready
    let n:=rs.length
    let W:=widths U
    let A:Assigns:=[(61,loadWord (startField which),src),(60,loadWord (startField which)+6*loadWord (startField which+1),src+6*n),
      (58,loadWord (middleField which),dst),(47,68*loadWord (header+7),W),(46,loadWord nextSide,bits)]
    let u:=vals A s
    obtain ⟨h0,a,b,c,d,e,t0,pre,t1,ids,measure,layout,widthsFit,plane,flags,rows⟩:=ready
    have srcFit:=layout.sourceHi
    have dstFit:=layout.targetHi
    have wFit:=layout.widthHi
    have bitsFit:=layout.bitsHi
    change src+6*n<R at srcFit
    change dst+3*n<R at dstFit
    change W+L'.length<R at wFit
    have UFit : U<R := by change 68*U+L'.length<R at wFit;omega
    have f0 : 151 ≤ startField which := by cases which <;> decide
    have f1 : startField which+1 ≤ 154 := by cases which <;> decide
    have f2 : 149 ≤ middleField which ∧ middleField which ≤ 150 := by cases which <;> decide
    have eval (q : NatState) (h:Frozen s q) (i a : ℕ) (lo:128 ≤ i) (hi:i<R) (r:s.mem i=a) (ok:a<R) : V R q (loadWord i) a :=
      atLit q lo hi ((h _ lo).trans r) ok
    have concrete : Allowed R s A := by
      intro x hx
      simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      all_goals refine ⟨by dsimp only;decide,?_⟩;intro q h
      · exact eval q h (startField which) src (by omega) (by omega) a (by omega)
      · have sa:=eval q h (startField which) src (by omega) (by omega) a (by omega)
        have sb:=eval q h _ n (by omega) (by omega) b (by omega)
        exact ⟨⟨sa.1,by exact ⟨by change 6<R;omega,sb.1⟩⟩,by change _+6*_=src+6*n;rw [sa.2,sb.2]⟩
      · exact eval q h (middleField which) dst (by omega) (by omega) c (by omega)
      · have u:=eval q h (header+7) U (by decide) (by change 135<R;omega) d UFit
        exact ⟨⟨by change 68<R;omega,u.1⟩,by change 68*(loadWord (header+7)).eval q.mem=W;rw [u.2];rfl⟩
      · exact eval q h nextSide bits (by decide) h0 e (by omega)
    have step : BEval R (loadArgs which) s 5 u := evalPlan A concrete s (fun _ _=>rfl)
    obtain ⟨ui,uo,frame⟩:=valuesKeep A s
    have un : (A.map Prod.fst).Nodup := by change ([61,60,58,47,46]:List ℕ).Nodup;decide
    have get (i : ℕ) (e : Expr) (x : ℕ) (h:(i,e,x)∈A) : u.mem i=x := loaded A s un h
    have high (i:ℕ) (hi:128 ≤ i) : u.mem i=s.mem i := by
      apply frame i
      intro x hx eq
      have h : i∈A.map Prod.fst := List.mem_map.mpr ⟨x,hx,eq⟩
      simp only [A,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    have pl : widthPlane W u.mem L := fun i x h=>(high _ (by have :=layout.widthLo;omega)).trans (plane i x h)
    have fl (i : ℕ) (h:i∈(pack t rs).1) : u.mem (bits+i)=bit side i := (high _ (by have :=layout.bitsLo;omega)).trans (flags i h)
    have rw' : wordsAt u.mem src (named w t rs) := fun i h=>(high _ (by have :=layout.sourceLo;omega)).trans (rows i h)
    obtain ⟨d,tr,di,doo,r57,r58,r59,new,plane',kept⟩:=native_next_parse_patch_relay.2 R src dst W bits w side t rs L L' syms u
      t0 pre t1 ids measure layout widthsFit pl fl rw' (get 46 (loadWord nextSide) _ (by simp [A]))
      (get 47 (68*loadWord (header+7)) _ (by simp [A])) (get 58 (loadWord (middleField which)) _ (by simp [A]))
      (get 60 (loadWord (startField which)+6*loadWord (startField which+1)) _ (by simp [A,n])) (get 61 (loadWord (startField which)) _ (by simp [A]))
    refine ⟨d,?_,di.trans ui,doo.trans uo,r57,r58,r59,new,plane',?_⟩
    · rw [show 10*rs.length+8=5+(10*rs.length+3) by omega]
      exact .seq step tr
    · intro i nr rg mw
      have remain : u.mem i=s.mem i := by
        apply frame i
        intro x hx eq
        apply nr
        apply Finset.mem_union.mpr
        left
        have h : i∈A.map Prod.fst := List.mem_map.mpr ⟨x,hx,eq⟩
        simpa [A] using h
      exact (kept i (fun h=>nr (Finset.mem_union.mpr (.inr h))) (by simpa only [relayLen] using rg) (by simpa only [idsBoth] using mw)).trans remain
  · intro x
    refine ⟨?_,relayRoom⟩
    cases x <;> dsimp [loadArgs,arguments,assigns,loadWord,Cmd.room,Expr.need,startField,middleField,nextSide] <;> decide
