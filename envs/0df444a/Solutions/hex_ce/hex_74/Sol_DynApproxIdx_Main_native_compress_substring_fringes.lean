-- Prove2me | solution 1 for DynApproxIdx.Main.native_compress_substring_fringes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:35:24.986772+00:00
-- url     : https://prove2.me/submissions/d4ee6aa7-d94b-40a1-b1e8-edb4c45c27df

import Definitions.hex_2e.hex_5a.Def_DynApproxIdx_Main_NativeSubstringCompression
import Theorems.hex_0e.hex_0c.Thm_DynApproxIdx_Main_native_intern_weighted_substring_runs
import Theorems.hex_2a.hex_95.Thm_DynApproxIdx_Main_native_prepare_substring_pass_input
import Theorems.hex_33.hex_aa.Thm_DynApproxIdx_Main_native_interned_parse_pass
import Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join
import Theorems.hex_c6.hex_2a.Thm_DynApproxIdx_Main_native_weighted_substring_run_formation
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
import Theorems.hex_c3.hex_e4.Thm_DynApproxIdx_Main_native_numeric_parse_formation
import Theorems.hex_11.hex_91.Thm_DynApproxIdx_Main_native_numeric_batch_intern
import Theorems.hex_20.hex_81.Thm_DynApproxIdx_Main_interned_numeric_recompression
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

namespace SubstringPassArena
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
end SubstringPassArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact SubstringPassArena.monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (SubstringPassArena.before _ p).2;omega
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)

private theorem arrCat {m : ℕ → ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hl : i<(a++b).length := by simp;omega
      rw [h i hl,getElem!_pos (a++b) i hl,getElem!_pos a i hi,List.getElem_append_left hi]
    · intro i hi
      have hl : a.length+i<(a++b).length := by simp;omega
      rw [Nat.add_assoc,h (a.length+i) hl,getElem!_pos (a++b) (a.length+i) hl,getElem!_pos b i hi,List.getElem_append_right (by omega : a.length≤a.length+i)]
      simp
  · rintro ⟨hl,hr⟩ i hi
    rw [List.length_append] at hi
    by_cases small : i<a.length
    · rw [hl _ small,getElem!_pos a i small,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_left small]
    · have good : i-a.length<b.length := by omega
      rw [show p+i=p+a.length+(i-a.length) by omega,hr _ good,getElem!_pos b (i-a.length) good,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_right (by omega)]

private theorem recLen (width : ℕ → ℕ) (x : Item) : (descriptor width x).length=6 := by
  cases x with | keep => rfl | make k => cases k <;> rfl
private theorem recordLen (width : ℕ → ℕ) (xs : List Item) : (records width xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (descriptor width x++records width xs).length=6*(xs.length+1);rw [List.length_append,recLen,ih];omega
private theorem index_inj {L : List ParseSymbol} (u : L.Nodup) {i j : ℕ} {a b : ParseSymbol}
    (hi : L[i]?=some a) (hj : L[j]?=some b) : i=j ↔ a=b := by
  constructor
  · intro eq;subst j;exact Option.some.inj (hi.symm.trans hj)
  · intro eq;subst b
    obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hi
    exact (List.getElem?_inj len u).mp (hi.trans hj.symm)
private def rowRel (L : List ParseSymbol) (r : ℕ×ℕ) (s : FragmentRow) := L[r.1]?=some s.1 ∧ r.2=s.2
private theorem rows_ok (L : List ParseSymbol) (nd : L.Nodup) {ids : List ℕ} {ss : List ParseSymbol}
    (validIds : spells L ids ss) : List.Forall₂ (rowRel L) (rows ids) (parseRuns ss) := by
  induction validIds with
  | nil => exact .nil
  | @cons i x ids ss hi tail ih =>
    cases a : rows ids with
    | nil =>
      rw [a] at ih
      have b : parseRuns ss=[] := List.forall₂_nil_left_iff.mp ih
      simp only [rows,parseRuns,a,b];exact .cons ⟨hi,rfl⟩ .nil
    | cons rr rs =>
      obtain ⟨j,n⟩ := rr
      rw [a] at ih
      cases b : parseRuns ss with
      | nil => rw [b] at ih;cases ih
      | cons q qs =>
        obtain ⟨y,m⟩ := q
        rw [b] at ih
        cases ih with
        | cons h ht =>
          obtain ⟨h0,h1⟩ := h
          change L[j]?=some y at h0
          change n=m at h1
          have same := index_inj nd hi h0
          by_cases eq : i=j
          · have c := same.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_true]
            exact .cons ⟨h0,by simp [h1]⟩ ht
          · have c := same.not.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_false]
            exact .cons ⟨hi,rfl⟩ (.cons ⟨h0,h1⟩ ht)
private theorem run_items (L : List ParseSymbol) (nd : L.Nodup) (ids : List ℕ) (ss : List ParseSymbol) (rel : spells L ids ss) :
    List.Forall₂ (fun a s => target L a=some s) (runItems ids) (runLevel ss) := by
  have g := rows_ok L nd rel
  unfold runItems runLevel
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply g.imp
  intro r s h
  simp [target,decode,h.1,h.2]
private theorem half_items (L : List ParseSymbol) (side : ℕ → Bool) (S : Finset ParseSymbol)
    (test : ∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) (ids : List ℕ) (ss : List ParseSymbol) (g : spells L ids ss) :
    List.Forall₂ (fun a s => target L a=some s) (halfItems side ids) (halfLevel S ss) := by
  induction ids using halfItems.induct side generalizing ss with
  | case1 => cases g;exact .nil
  | case2 x =>
    cases g with
    | cons hi t => cases t;exact .cons hi .nil
  | case3 i j rest pass ih =>
    cases g with
    | cons a t => cases t with
      | cons b t =>
        have yes : side i=true ∧ side j=false := by simpa using pass
        have use := (test _ _ a).mp yes.1
        have no : _ ∉ S := fun h => by have := (test _ _ b).mpr h;rw [yes.2] at this;contradiction
        simp only [halfItems,pass,ite_true,halfLevel,use,no,not_false_eq_true,and_self]
        exact .cons (by simp [target,decode,a,b]) (ih _ t)
  | case4 i j rest fail ih =>
    cases g with
    | cons a t =>
      cases t with
      | cons b t =>
        rename_i y tailS
        rename_i x
        have no : ¬(x∈S ∧ y∉S) := by
          intro h
          have pi := (test _ _ a).mpr h.1
          have pj : side j=false := by cases e : side j <;> simp_all only [Bool.true_eq_false];exact h.2 ((test _ _ b).mp e)
          exact fail (by simp [pi,pj])
        simp only [halfItems,fail,ite_false,halfLevel,no]
        exact .cons a (ih _ (.cons b t))
private theorem rows_length (ids : List ℕ) : (rows ids).length ≤ ids.length := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    cases hr : rows xs with
    | nil => simp [rows,hr]
    | cons rr rs =>
      obtain ⟨y,n⟩ := rr
      rw [hr] at ih
      simp only [rows,hr]
      split <;> simp only [List.length_cons] at * <;> omega
private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem rowKeys (xs : List ℕ) {y n} (mem : (y,n)∈rows xs) : y∈xs ∧ n≤xs.length := by
  induction xs generalizing y n with
  | nil => simp [rows] at mem
  | cons h xs ih =>
    cases prev : rows xs with
    | nil =>
      simp only [rows,prev,List.mem_singleton,Prod.mk.injEq] at mem
      obtain ⟨rfl,rfl⟩:=mem;simp
    | cons rr rs =>
      obtain ⟨z,k⟩:=rr
      have front := ih (y:=z) (n:=k) (by rw [prev];simp)
      by_cases eq : h=z
      · simp only [rows,prev,if_pos eq,List.mem_cons,Prod.mk.injEq] at mem
        rcases mem with ⟨rfl,rfl⟩|tail
        · exact ⟨by simp,by simp;omega⟩
        · have rest := ih (y:=y) (n:=n) (by rw [prev];exact List.mem_cons_of_mem _ tail)
          exact ⟨List.mem_cons_of_mem _ rest.1,by simp;omega⟩
      · simp only [rows,prev,if_neg eq,List.mem_cons,Prod.mk.injEq] at mem
        rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|tail
        · exact ⟨by simp,by simp⟩
        · exact ⟨List.mem_cons_of_mem _ front.1,by simp;omega⟩
        · have rest := ih (y:=y) (n:=n) (by rw [prev];exact List.mem_cons_of_mem _ tail)
          exact ⟨List.mem_cons_of_mem _ rest.1,by simp;omega⟩

private theorem goodItems (B : ℕ) (mode : Pass) (side : ℕ→Bool) (xs : List ℕ) (big : 2<B) (len : xs.length<B)
    (small : ∀j∈xs,j<B) : (items mode side xs).length≤xs.length ∧ ∀x∈items mode side xs,ready B x := by
  cases mode with
  | runs =>
    refine ⟨by simpa [items,runItems] using rows_length xs,?_⟩
    intro x h
    obtain ⟨⟨y,n⟩,mem,rfl⟩:=List.mem_map.mp (show x∈(rows xs).map (fun r => Item.make (.power r.1 r.2)) from h)
    have ok:=rowKeys xs mem
    exact ⟨by change 1<B;omega,small y ok.1,by change n<B;omega⟩
  | pairs =>
    refine ⟨half_length side xs,?_⟩
    change ∀x∈halfItems side xs,ready B x
    clear len
    induction xs using halfItems.induct side with
    | case1 => simp [halfItems]
    | case2 x => simpa [halfItems,ready] using (small x (by simp))
    | case3 x y xs hit ih =>
      rw [halfItems,if_pos hit];intro e mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨big,small x (by simp),small y (by simp)⟩
      · exact ih (fun z hz => small z (by simp [hz])) e rest
    | case4 x y xs no ih =>
      rw [halfItems,if_neg no];intro e mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact small x (by simp)
      · exact ih (fun z hz => small z (List.mem_cons_of_mem _ hz)) e rest

private theorem spanOf (L : List ParseSymbol) (width : ℕ→ℕ) (widths : ∀ i a,L[i]?=some a → width i=a.spell.length)
    (x : Item) (sym : ParseSymbol) (g : target L x=some sym) : (descriptor width x)[4]! = sym.spell.length := by
  cases x with
  | keep i => exact widths i sym g
  | make k =>
    cases k with
    | letter i =>
      change some (ParseSymbol.letter i)=some sym at g;obtain rfl:=Option.some.inj g;rfl
    | power i n =>
      cases h : L[i]? with
      | none => simp [target,decode,h] at g
      | some a =>
        simp only [target,decode,h,Option.map_some,Option.some.injEq] at g
        subst sym;change n*width i=(List.replicate n a.spell).flatten.length
        simp [widths i a h,List.length_flatten]
    | pair i j =>
      cases a : L[i]? <;> cases b : L[j]? <;> simp [target,decode,a,b] at g
      subst sym;simp [descriptor,ParseSymbol.spell,widths i _ a,widths j _ b]

private theorem charges {n m} (h : n ≤ m) : wordCharge n≤wordCharge m ∧ stepCharge n ≤ stepCharge m := by
  have lg : logBound n≤logBound m := Nat.add_le_add_right (Nat.log_mono_right (show n+2 ≤ m+2 by omega) : Nat.log 2 (n+2)≤_) 1
  have sq:=Nat.pow_le_pow_left lg 2;unfold wordCharge stepCharge;omega

open NativeWeightedRunFormation NativeWeightedSubstringPass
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

private theorem idSmall (bs : List NativeWeightedRunFormation.Block) {B} (ok : ∀b∈bs,0<b.2 ∧ b.1<B) : ∀x∈expand bs,x<B := by
  intro x hx
  obtain ⟨b,hb,hx⟩:=List.mem_flatMap.mp hx
  exact List.eq_of_mem_replicate hx ▸ (ok b hb).2

private theorem packCount (rs : List Item) (t : Table) (good : valid t) : count (pack t rs).2≤count t+rs.length := by
  induction rs generalizing t with
  | nil => simp [pack]
  | cons a rs ih =>
    cases a with
    | keep i =>
      have := ih t good
      change count (pack t rs).2 ≤ _;simp only [List.length_cons];omega
    | make k =>
      obtain ⟨valid',_,_,_,pop,_⟩:=ordered_signature_name_interning t k good
      have := ih (intern t k).2 valid'
      change count (pack (intern t k).2 rs).2 ≤ _;simp only [List.length_cons];omega
private theorem meaning (t : Table) (L ss : List ParseSymbol) (model : models t L) (xs : List ℕ) (rel : spells L xs ss)
    (w : ℕ→ℕ) (widths : ∀ i a,L[i]?=some a → w i=a.spell.length) (side : ℕ→Bool) (S : Finset ParseSymbol)
    (mode : Pass) (test : mode=Pass.pairs → ∀ i a,L[i]?=some a → (side i=true ↔ a∈S)) :
    let rs:=items mode side xs
    (∃ L', L <+: L' ∧ models (pack t rs).2 L' ∧ spells L' (pack t rs).1 (symbols mode S ss) ∧ L'.length≤L.length+xs.length) ∧
    spans w rs (symbols mode S ss) := by
  have num:=interned_numeric_recompression t L model xs ss rel
  cases mode with
  | runs =>
    refine ⟨num.1,?_⟩
    exact (run_items L model.2.1 xs ss rel).imp (fun {x a} h => spanOf L w widths x a h)
  | pairs =>
    refine ⟨num.2 side S (test rfl),?_⟩
    exact (half_items L side S (test rfl) xs ss rel).imp (fun {x a} h => spanOf L w widths x a h)


open NativeSubstringPassInput NativeSubstringCompression SubstringFringeView
open DynBrooks
private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

private theorem encoded_row (L : Option FragmentRow) : compactRow L=parseRuns (rowTokens L) := by
  cases L with
  | none => rfl
  | some v =>
    obtain ⟨x,n⟩ := v
    cases n with
    | zero => rfl
    | succ n => simp [compactRow,rowTokens,rep_rows]

private theorem joinedRoom (mode : Pass) : (code mode).room := by
  refine ⟨native_prepare_substring_pass_input.2.1 mode,⟨by decide,by decide⟩,?_⟩
  cases mode
  · exact native_intern_weighted_substring_runs.1.2
  · exact native_interned_parse_pass.1.2 .pairs

private theorem joinedKernel : Kernel := by
  refine ⟨?_,joinedRoom⟩
  intro R j s hb tableValid
  obtain ⟨good,ready,safe,bf,big,cnt,small,raw,ncap,low,heap,scratch,cap,radix,free,b,d,e,root⟩:=hb
  obtain ⟨pre,u,bound,prep,cursor,out,ui,uo,fr⟩:=native_prepare_substring_pass_input.1 j.mode R j.plan j.w j.side s good ready
  change u.mem 35=j.plan.dst+3*j.n at cursor
  let v:=u.put 57 (u.mem 35)
  have vf {i : ℕ} (h : i≠57) : v.mem i=u.mem i := by simp [v,NatState.put,Function.update_of_ne h]
  have ok : BEval R (.set 57 (reg 35)) u 1 v := .set ⟨Or.inl (by decide),by omega⟩
  have v57 : v.mem 57=j.plan.dst+3*j.n := by simpa [v,NatState.put] using cursor
  have need {i : ℕ} (fit : i<j.plan.dst) (nr : i∉({30,33,35,57}:Finset ℕ)) : v.mem i=s.mem i :=
    (vf (by simp at nr;tauto)).trans (fr _ (by simp at nr ⊢;tauto) (.inl fit))
  have v1 := (need (i:=1) (by omega) (by decide)).trans radix
  have v6 := (need (i:=6) (by omega) (by decide)).trans free
  have v58 := (need (i:=58) (by omega) (by decide)).trans b
  have v59 := (need (i:=59) (by omega) (by decide)).trans d
  have v60 := (need (i:=60) (by omega) (by decide)).trans e
  have vr:=optTransport _ s v 50 50 root le_rfl (need (by omega) (by decide)) (fun i hi lt=>need (by omega) (by simp;omega))
  have vs:=arrChange out (m':=v.mem) (fun i lo _=>vf (by omega))
  have eqs := native_prepare_substring_pass_input.2.2.1 j.w j.side j.plan.items
  have suffixRun :
      ∃ (cost words : ℕ) (z : NatState),cost≤work j.N j.n ∧ words≤wordCharge j.N*j.n ∧
        BEval R (suffix j.mode) v cost z ∧ z.input=v.input ∧ z.output=v.output ∧
        j.after R words z ∧ valid (pack j.t j.rows).2 ∧
        ∀i,i∉registers → (i<j.top ∨ j.top+words ≤ i) → (i<z.mem 61 ∨ j.last ≤ i) → z.mem i=v.mem i := by
    obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
    cases mode with
    | runs =>
      exact native_intern_weighted_substring_runs.1.1 R B top g.dst last w g.items t v
        ⟨safe,bf,big,cnt,small,raw,ncap,low,heap,scratch,cap,v1,v6,v58,v57,v59,v60,vr,eqs.1 ▸ vs⟩ tableValid
    | pairs =>
      let ids := g.items.map Prod.fst
      have idlim (i : ℕ) (hi : i∈ids) : i<B := by
        obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hi;exact (small p hp).2
      have run:=native_interned_parse_pass.1.1 R B top g.dst last w side .pairs ids t v
        ⟨safe,bf,big,cnt,idlim,raw,by simpa [ids,List.length_map,Job.N,Job.n] using ncap,low,
        by simpa [ids,Job.N,Job.n] using heap,by simpa [ids,Job.n] using scratch,cap,v1,v6,v58,
        by simpa [ids,Job.n] using v57,v59,v60,vr,eqs.2 ▸ vs⟩ tableValid
      simpa only [ids,List.length_map,Job.N,Job.n,Job.after,Job.rows,Job.ids,NativeSubstringCompression.text,suffix] using run
  obtain ⟨k,words,z,kt,wt,act,zi,zo,after,valid',kept⟩:=suffixRun
  refine ⟨_,words,z,?_,wt,.seq prep (.seq ok act),zi.trans ui,zo.trans uo,after,valid',?_⟩
  · change pre+(1+k)≤6*j.n+5+work j.N j.n
    change pre ≤ 6*j.n+4 at bound;omega
  · intro i nr ar outside input
    have split : i∉({30,33,35}:Finset ℕ) ∧ i∉registers := by simpa only [used,Finset.notMem_union] using nr
    have n57 : i≠57 := by intro eq;subst i;exact split.2 (by simp [registers])
    exact (kept i split.2 ar outside).trans ((vf n57).trans (fr i split.1 input))
private def symbolEnd (mode : Pass) (e : Option FragmentRow) := match mode with
  | .runs => rowTokens e
  | .pairs => (compactRow e).map Prod.fst

private theorem targetEq (mode : Pass) (S : Finset ParseSymbol) (a b : List ParseSymbol) (l r : Option FragmentRow) :
    compress (op mode S) a l r b=symbols mode S (a++symbolEnd mode l++symbolEnd mode r++b) := by
  cases mode with
  | runs => simp only [op,compress,encoded_row,mergeRows,recompression_boundary_join.1,symbolEnd,symbols,runLevel]
  | pairs => rfl

private theorem textAppend (mode : Pass) (a b : List Packet) : NativeSubstringCompression.text mode (a++b)=NativeSubstringCompression.text mode a++NativeSubstringCompression.text mode b := by
  cases mode <;> simp [NativeSubstringCompression.text,NativeWeightedRunFormation.expand,List.flatMap_append]
private theorem textUnits (mode : Pass) (xs : List ℕ) : NativeSubstringCompression.text mode (units xs)=xs := by
  induction xs with
  | nil => cases mode <;> rfl
  | cons x xs ih =>
    change NativeSubstringCompression.text mode ([(x,1)]++units xs)=x::xs
    rw [textAppend,ih];cases mode <;> rfl
private theorem spellRepeat {L : List ParseSymbol} {i x} (ok : L[i]?=some x) (n : ℕ) : spells L (List.replicate n i) (List.replicate n x) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ,List.replicate_succ];exact .cons ok ih
private theorem spellEnd (mode : Pass) (L : List ParseSymbol) (e : EndRow) (z : Option FragmentRow) (ok : relates L e z) :
    spells L (NativeSubstringCompression.text mode e.toList) (symbolEnd mode z) := by
  cases e with
  | none => cases z with | none => cases mode <;> exact .nil | some r => exact False.elim ok
  | some p =>
    obtain ⟨i,n⟩:=p
    cases z with
    | none => exact False.elim ok
    | some row =>
      obtain ⟨x,m⟩:=row
      obtain ⟨hx,rfl,pos⟩:=ok
      cases mode with
      | runs => simpa [NativeSubstringCompression.text,NativeWeightedRunFormation.expand,symbolEnd,rowTokens] using spellRepeat hx n
      | pairs =>
        simp only [NativeSubstringCompression.text,symbolEnd,compactRow,if_neg (Nat.ne_of_gt pos),Option.toList_some,List.map_cons,List.map_nil]
        exact .cons hx .nil
private theorem endPositive {L z e} (rel : relates L e z) : ∀p∈e.toList,0<p.2 := by
  cases e with
  | none => simp
  | some p =>
    obtain ⟨i,n⟩:=p
    cases z with
    | none => exact False.elim rel
    | some row =>
      obtain ⟨x,m⟩:=row
      have ⟨_,eq,pos⟩:=rel
      simp [eq,pos]
private theorem allPositive (g : Plan) {L l r} (left : relates L g.leftEnd l) (right : relates L g.rightEnd r) : ∀p∈g.items,0<p.2 := by
  intro p h
  simp only [Plan.items,blocks,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · obtain ⟨_,_,rfl⟩:=List.mem_map.mp h;exact Nat.zero_lt_one
  · exact endPositive left _ h
  · exact endPositive right _ h
  · obtain ⟨_,_,rfl⟩:=List.mem_map.mp h;exact Nat.zero_lt_one
private theorem rowCount (j : Job) (positive : ∀p∈j.plan.items,0<p.2) : j.rows.length≤j.n := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs => exact lengthBound g.items positive
  | pairs => simpa only [Job.rows,Job.n,Job.ids,items,NativeSubstringCompression.text,List.length_map] using half_length side (g.items.map Prod.fst)

private theorem joinedMeaning : Meaning := by
  intro j L a b l r S model la rb le' re' widths bits target
  have incoming : spells L j.ids (a++symbolEnd j.mode l++symbolEnd j.mode r++b) := by
    change spells L (NativeSubstringCompression.text _ (units j.plan.leftIds++j.plan.leftEnd.toList++j.plan.rightEnd.toList++units j.plan.rightIds)) _
    simp only [textAppend,textUnits]
    exact List.rel_append (List.rel_append (List.rel_append la (spellEnd _ _ _ _ le')) (spellEnd _ _ _ _ re')) rb
  obtain ⟨⟨L',pre,model',named,_⟩,spans'⟩:=meaning j.t L _ model j.ids incoming j.w widths j.side S j.mode bits
  have nr := rowCount j (allPositive _ le' re')
  have lim:=packCount j.rows j.t model.1
  have lsize : L'.length=count (pack j.t j.rows).2 := model'.2.2.1
  have oldSize : L.length=count j.t := model.2.2.1
  refine ⟨L',pre,model',?_,by omega,?_⟩
  · change spells L' _ (compress _ _ _ _ _);rw [targetEq];exact named
  · change spans _ _ (compress _ _ _ _ _);rw [targetEq];exact spans'
theorem solution : Kernel ∧ Meaning ∧ Physical := by
  refine ⟨joinedKernel,joinedMeaning,?_⟩
  intro σ bits j L a b l r S P ω pc c cmd wide entry linked before model al br le' re' widths bits' target
  obtain ⟨n,words,d,nt,wt,act,di,do',after,_,frame⟩:=joinedKernel.1 (cap σ) j (observe c) before model.1
  obtain ⟨d6,d59,d61,root,fields⟩:=after
  change d.mem 61+6*j.rows.length=j.last at d61
  have start : Matches (observe c) (view c) := ⟨fun _ _ => rfl,rfl,rfl⟩
  obtain ⟨m,mt,exit,aligned,inside,coins⟩:=native_command_link cmd (joinedKernel.2 j.mode) σ bits wide (observe c) d n act P ω pc c entry linked start
  let out:=run P ω c m
  have rg (i : ℕ) (h : i<64) : (out.mem i).toNat=d.mem i := aligned.mem i (Or.inl h)
  obtain ⟨L',pre,valid',spelled,lim,rawWidths⟩:=joinedMeaning j L a b l r S model al br le' re' widths bits'
  obtain ⟨_,_,_,_,_,_,_,_,_,lo,room,cap,_⟩:=before
  have nl:=rowCount j (allPositive _ le' re')
  have low : 128 ≤ d.mem 61 := by omega
  have ptr:= rg 61 (by decide)
  refine ⟨m,words,L',mt.trans (Nat.mul_le_mul_left _ nt),wt,exit,?_,pre,valid',spelled,lim,rawWidths,aligned.input.trans di,aligned.output.trans do',?_,inside,coins⟩
  · refine ⟨(rg 6 (by decide)).trans d6,(rg 59 (by decide)).trans d59,?_,
      optTransport _ d (observe out) 50 50 root le_rfl (rg 50 (by decide)) (fun i hi _ => aligned.mem i (Or.inr hi)),?_⟩
    · change (out.mem 61).toNat+6*j.rows.length=j.last;rwa [ptr]
    · change wordsAt (observe out).mem ((out.mem 61).toNat) _;rw [ptr]
      exact arrChange fields (fun i hi _ => aligned.mem i (Or.inr (by omega)))
  · intro i ext nr ar fr scratch
    apply BitVec.eq_of_toNat_eq
    exact (aligned.mem i ext).trans (frame i nr ar (by change i<(out.mem 61).toNat ∨ j.last ≤ i at fr; rwa [ptr] at fr) scratch)
