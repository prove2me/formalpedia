-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_sampled_solo_fringe
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:03:13.719481+00:00
-- url     : https://prove2.me/submissions/ef03252f-d1e3-449a-8672-4b7253efca56

import Definitions.hex_17.hex_8b.Def_DynApproxIdx_Main_NativePublishFringeSolo
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open NativeSubstringArmExecution NativeSubstringCompression NativeWeightedRunFormation NativeFringeLayerController NativeFringeSlabPlacement
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem regVal {R i v : ℕ} (s : NatState) (tiny : i<64) (eq : s.mem i=v) (fit : v<R) : V R s (reg i) v :=
  ⟨⟨Or.inl tiny,eq.trans_lt fit⟩,eq⟩
private theorem storeVal {R ptr off x v : ℕ} (s : NatState) {e : Expr} (whereAt : s.mem 63=ptr) (low : 128 ≤ ptr) (cap : ptr+off<R)
    (value : V R s e v) (addr : x=ptr+off) : BEval R (.store (pointer 63 off) e) s 1 (s.put x v) := by
  have act : BEval R (.store (pointer 63 off) e) s 1 _ :=
    .store ⟨⟨Or.inl (by decide),by omega⟩,by change off<R;omega⟩ (Or.inr (by change 128 ≤ s.mem 63+off;omega)) value.1
  have eq : (pointer 63 off).eval s.mem=x := by simp [pointer,Expr.eval,Op.nat,whereAt,addr]
  rw [←eq,←value.2];exact act
private theorem rows_repeat (x n : ℕ) (xs : List ℕ) :
    rows (List.replicate (n+1) x ++ xs) =
      match rows xs with
      | [] => [(x,n+1)]
      | (y,k)::ys => if x=y then (x,k+(n+1))::ys else (x,n+1)::(y,k)::ys := by
  induction n with
  | zero =>
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,rows];rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,rows,ih]
    cases prev : rows xs with
    | nil => simp
    | cons h tail =>
      obtain ⟨y,k⟩:=h
      by_cases eq : x=y <;> simp [eq,Nat.add_assoc]

private theorem diffLen (x : NativeWeightedRunFormation.Block) (bs : List NativeWeightedRunFormation.Block) (positive : 0<x.2) :
    (runItems (expand bs)).length≤(runItems (expand (x::bs))).length ∧
    (runItems (expand (x::bs))).length≤(runItems (expand bs)).length+1 := by
  obtain ⟨id,m⟩ := x
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by exact Nat.ne_of_gt positive)
  simp only [runItems,List.length_map]
  change (rows (expand bs)).length ≤ (rows (List.replicate (n+1) id ++ expand bs)).length ∧ (rows (List.replicate (n+1) id ++ expand bs)).length ≤ (rows (expand bs)).length+1
  rw [rows_repeat]
  cases prev : rows (expand bs) with
  | nil => simp
  | cons h more =>
    obtain ⟨y,k⟩:=h
    by_cases eq : id=y <;> simp [eq]


private theorem lengthBound (bs : List NativeWeightedRunFormation.Block) (pos : ∀ b∈bs,0<b.2) : (runItems (expand bs)).length≤bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have le := (diffLen b bs (pos b (by simp))).2
    have := ih (fun z hz => pos z (by simp [hz]))
    simp only [List.length_cons];omega

private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem rowCount (j : Job) (positive : ∀p∈j.plan.items,0<p.2) : j.rows.length≤j.n := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs => exact lengthBound g.items positive
  | pairs => simpa only [Job.rows,Job.n,Job.ids,items,NativeSubstringCompression.text,List.length_map] using half_length side (g.items.map Prod.fst)

private theorem namedLen (w : ℕ→ℕ) (t : Table) (rs : List Item) : (named w t rs).length=6*rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    let p:=NumericParsePass.put t x
    change (filled w x p.1++named w p.2 xs).length=6*(xs.length+1)
    have len : (filled w x p.1).length=6 := by cases x with | keep=>rfl | make k=>cases k <;>rfl
    rw [List.length_append,len,ih];omega

private theorem cellReg {R header off v : ℕ} (s : NatState) (r63 : s.mem 63=header) (low : 128 ≤ header)
    (cap : header+off<R) (eq : s.mem (header+off)=v) (small : v<R) : V R s (cell 63 off) v := by
  have raw : (cell 63 off).eval s.mem=v := by simpa [cell,pointer,Expr.eval,Op.nat,r63] using eq
  refine ⟨?_,raw⟩
  exact ⟨⟨⟨Or.inl (by decide),by omega⟩,by change off<R;omega⟩,Or.inr (by change 128 ≤ s.mem 63+off;omega),raw.trans_lt small⟩

open NativeFringeLayerController NativeFragmentSplit NativeFragmentEndpoint NativeParseInfo NativeContextRead IndexedFragmentKeys SubstringFringeView
private theorem closeSingle {R header pos rows} (s : NatState) (lo : 128 ≤ header) (hc : header+11<R) (pc : pos<R) (rc : rows<R)
    (r63 : s.mem 63=header) (seven : s.mem (header+7)=pos) (eight : s.mem (header+8)=rows) :
    ∃ d : NatState,BEval R onlyLeft s 3 d ∧ d.mem (header+9)=pos ∧ d.mem (header+10)=rows ∧ d.mem (header+8)=0 ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀i,i≠header+9 → i≠header+10 → i≠header+8 → d.mem i=s.mem i := by
  let a:=s.put (header+9) pos
  let b:=a.put (header+10) rows
  let d:=b.put (header+8) 0
  have f {i} (h : i≠header+9) : a.mem i=s.mem i := putEq _ _ _ _ h
  have g {i} (h : i≠header+10) : b.mem i=a.mem i := putEq _ _ _ _ h
  have k {i} (h : i≠header+8) : d.mem i=b.mem i := putEq _ _ _ _ h
  have a63 := (f (by omega : 63≠header+9)).trans r63
  have b63 := (g (by omega : 63≠header+10)).trans a63
  have p7:=cellReg s r63 lo (by omega) seven pc
  have p8:=cellReg a a63 lo (by omega) ((f (by omega)).trans eight) rc
  refine ⟨d,.seq (storeVal (off:=9) s r63 lo (by omega) p7 rfl) (.seq (storeVal (off:=10) a a63 lo (by omega) p8 rfl) (storeVal (off:=8) b b63 lo (by omega) (litV b (by omega : 0<R)) rfl)),
    ?_,?_,by simp [d,NatState.put],rfl,rfl,fun i h g' k'=>(k k').trans ((g g').trans (f h))⟩
  · rw [k (by omega),g (by omega)];simp [a,NatState.put]
  · rw [k (by omega)];simp [b,NatState.put]

private theorem packLength (t : Table) (rs : List Item) : (pack t rs).1.length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp [pack,ih]
private theorem spelledLength {t : Table} {rs : List Item} {L ss : List ParseSymbol} (rel : spells L (pack t rs).1 ss) : rs.length=ss.length := (packLength ..).symm.trans rel.length_eq

private theorem newId (t : Table) (x : Item) (good : valid t) :
    let out:=NumericParsePass.put t x
    valid out.2 ∧ ∀ i,count t ≤ i → i<count out.2 → i=out.1 := by
  cases x with
  | keep id=>exact ⟨good,fun i lo hi=>by change i<count t at hi;omega⟩
  | make k=>
    obtain ⟨ok,_,_,_,cap,_⟩:=ordered_signature_name_interning t k good
    refine ⟨ok,?_⟩
    intro i lo bound
    change i<count (intern t k).2 at bound
    change i=(intern t k).1
    cases hit : (lookup k t).found with
    | none=>rw [show (intern t k).1=count t by simp [intern,hit]];omega
    | some id=>rw [show (intern t k).2=t by simp [intern,hit]] at bound;omega
private theorem coverage (t : Table) (xs : List Item) (good : valid t) (i : ℕ) (lo : count t ≤ i) (hi : i<count (pack t xs).2) : i∈(pack t xs).1 := by
  induction xs generalizing t with
  | nil=>change i<count t at hi;omega
  | cons x xs ih=>
    let out:=NumericParsePass.put t x
    obtain ⟨ok,new⟩:=newId t x good
    change i<count (pack out.2 xs).2 at hi
    change i∈out.1::(pack out.2 xs).1
    by_cases lower : i<count out.2
    · exact List.mem_cons.mpr (Or.inl (new i lo lower))
    · exact List.mem_cons_of_mem _ (ih out.2 ok (by omega) hi)
private theorem readyModel {R : ℕ} (a : Invocation) (s : NatState) (h : a.ready R s) : models a.job.t a.vocab := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,m,_⟩:=h
  exact m
theorem solution : NativePublishFringeSolo.Spec := by
  refine ⟨?_,?_⟩
  · intro R w a s z L ready heapUsed hc ptr out
    have orig:=readyModel a s ready
    obtain ⟨_,_,_,_,_,positive,_,_,top,hl,_,_,_,_,heap,space,cap,_,r63,_⟩:=ready
    obtain ⟨pre,model,spelled,lim,spans',top3,root4,start7,rows8,sz,buf,tree⟩:=out
    have count:=rowCount a.job (fun p hp=>(positive p hp).1)
    have st : a.job.plan.dst ≤ z.mem 61 := by omega
    have lo : 128 ≤ a.header := by omega
    obtain ⟨d,close,p9,p10,p8,di,doo,frame⟩:=closeSingle z lo hc (by omega) (by omega) ptr start7 rows8
    have p4: d.mem (a.header+4)=z.mem 50 := (frame _ (by omega) (by omega) (by omega)).trans root4
    have dt:=optTransport (top:=a.job.top+w) (later:=a.job.top+w) _ z (d.put 50 (d.mem (a.header+4))) 50 50 tree le_rfl (by simpa [NatState.put] using p4)
      (fun i near far=>(putEq _ _ _ _ (by omega)).trans (frame i (by omega) (by omega) (by omega)))
    have left:=arrChange buf (m':=d.mem) (fun i near far=>by rw [namedLen] at far;exact frame _ (by omega) (by omega) (by omega))
    have blankOK : (blank (z.mem 61)).stored d.mem L [] := by
      refine ⟨?_,List.Forall₂.nil,?_⟩
      · intro i hi;change i < 0 at hi;omega
      · exact List.Forall₂.nil
    have after3: d.mem (a.header+3)=a.job.top+w := (frame _ (by omega) (by omega) (by omega)).trans top3
    have after7: d.mem (a.header+7)=z.mem 61 := (frame _ (by omega) (by omega) (by omega)).trans start7
    refine ⟨d,close,⟨pre,model,dt,after3,
        ⟨left,spelled,spans'⟩,blankOK,p9,p10.trans (spelledLength spelled),
        after7,p8,fun i lo hi=>Or.inl (coverage _ _ orig.1 i (orig.2.2.1 ▸ lo) (model.2.2.1 ▸ hi))⟩,⟨st,sz.le⟩,⟨st,by change z.mem 61+6*0≤a.job.last;omega⟩,lim,di,doo,fun i a b c=>frame i b c a⟩
  · dsimp [onlyLeft,pointer,cell,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide
