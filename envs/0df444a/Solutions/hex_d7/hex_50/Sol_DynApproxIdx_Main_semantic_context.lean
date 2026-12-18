-- Prove2me | solution 1 for DynApproxIdx.Main.semantic_context
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:45:05.168767+00:00
-- url     : https://prove2.me/submissions/9087c4bf-cb7d-4452-bb35-17ac71c63bd3

import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead
namespace DynApproxIdx.Main.NativeContextRead
open NativeNumericFormation NativeParseInfo SignatureArena
set_option maxHeartbeats 800000
private theorem pc (op : FragmentPass) (s : List ParseSymbol) : (op.apply s).length ≤ s.length := by
  cases op with
  | runs =>
    simp only [FragmentPass.apply,runLevel,List.length_map]
    induction s with
    | nil => simp [parseRuns]
    | cons x xs ih =>
      rw [parseRuns]
      split <;> (try split) <;> simp_all <;> omega
  | half L =>
    simp only [FragmentPass.apply]
    induction s using List.twoStepInduction with
    | nil => simp [halfLevel]
    | singleton => simp [halfLevel]
    | cons_cons x y xs ih it =>
      try specialize it y
      try specialize ih y
      rw [halfLevel]
      split <;> simp only [List.length_cons] at * <;> omega

private def GoodS (R : ℕ) (a : Summary) :=
  a.parents ≤ a.count ∧ a.leading ≤ a.count ∧ a.trailing ≤ a.count ∧
  a.first < R ∧ a.last < R ∧ a.firstSide < R ∧ a.lastSide < R

private theorem goodN (op : FragmentPass) (name : ParseSymbol → ℕ) (s : List ParseSymbol)
    (R : ℕ) (hr : 1 < R) (hn : ∀ u ∈ s, name u + 1 < R) : GoodS R (numeric op name s) := by
  have opt (a : Option ParseSymbol) (h : ∀ u ∈ a, u ∈ s) :
      (a.map (fun x => name x+1)).getD 0 < R ∧ (a.map (flag op)).getD 0 < R := by
    cases a with
    | none => simp; omega
    | some x =>
      refine ⟨hn x (h x rfl),?_⟩
      cases op <;> simp [flag] <;> (try split_ifs) <;> omega
  have hh := opt s.head? (by intro u hu; exact List.mem_of_mem_head? hu)
  have ht := opt s.getLast? (by intro u hu; exact List.mem_of_mem_getLast? hu)
  have preBound (xs : List ParseSymbol) : MeasuredParseEndpoints.runPrefix xs ≤ xs.length :=
    by
      unfold MeasuredParseEndpoints.runPrefix
      generalize (fun x => decide (some x = xs.head?)) = p
      induction xs with
      | nil => simp
      | cons x xs ih => rw [List.takeWhile_cons]; split <;> simp_all
  have tail := preBound s.reverse
  rw [List.length_reverse] at tail
  exact ⟨pc op s,preBound s,tail,hh.1,ht.1,hh.2,ht.2⟩

private theorem fitsG {R : ℕ} {a b : Summary} (ha : GoodS R a) (hb : GoodS R b)
    (hc : a.count + b.count < R) (hr : a.raw + b.raw < R) : fits R a b := by
  unfold GoodS at *
  simp [fits,Bounds,Summary.words]
  all_goals split_ands <;> omega

private theorem mergeG {R : ℕ} {a b : Summary} (mode : Pass) (ha : GoodS R a) (hb : GoodS R b) :
    GoodS R (combine mode a b) := by
  unfold GoodS at *
  simp only [combine]
  split_ifs <;> omega

private def OK (R n m : ℕ) : Option Summary → Prop
  | none => n < R ∧ m < R
  | some a => GoodS R a ∧ a.count+n < R ∧ a.raw+m < R

private theorem stepG {R n m : ℕ} (mode : Pass) (r : Bool) (acc : Option Summary) (x : Summary)
    (gx : GoodS R x) (ha : OK R (x.count+n) (x.raw+m) acc) :
    safe mode r R acc x ∧ OK R n m (add mode r acc x) := by
  cases acc with
  | none => exact ⟨trivial,gx,ha⟩
  | some a =>
    obtain ⟨ga,hc,hr⟩ := ha
    cases r
    · refine ⟨fitsG (a:=a) (b:=x) ga gx (by omega) (by omega),mergeG mode ga gx,?_,?_⟩ <;>
        simp only [combine,first, Bool.false_eq_true, ↓reduceIte] <;> omega
    · refine ⟨fitsG (a:=x) (b:=a) gx ga (by omega) (by omega),mergeG mode gx ga,?_,?_⟩ <;>
        simp only [combine,first, ↓reduceIte] <;> omega

private theorem enoughG (op : FragmentPass) (r : Bool) (R : ℕ)
    (d : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (hr : 1 < R)
    (t : Bin) (n : ℕ) (acc : Option Summary)
    (hn : ∀ u ∈ word d t, name u + 1 < R)
    (ha : OK R (word d t).length (fragmentSpelling (word d t)).length acc) :
    enough (kind op) r R (groups r (fun a => numeric op name (word d a)) t n) acc := by
  induction t generalizing n acc with
  | tip p i =>
    rw [groups]
    split
    · trivial
    · exact ⟨(stepG (n:=0) (m:=0) (kind op) r acc _ (goodN op name _ R hr hn) ha).1,trivial⟩
  | fork p a b ia ib =>
    rw [groups]
    split
    · trivial
    split
    · exact ⟨(stepG (n:=0) (m:=0) (kind op) r acc _ (goodN op name _ R hr hn) ha).1,trivial⟩
    simp only [word,List.mem_append] at hn
    have na : ∀ u ∈ word d a, name u+1 < R := fun u h => hn u (.inl h)
    have nb : ∀ u ∈ word d b, name u+1 < R := fun u h => hn u (.inr h)
    simp only [word,fragmentSpelling,List.flatMap_append,List.length_append] at ha
    have hb : OK R ((word d b).length+(word d a).length)
        ((fragmentSpelling (word d b)).length+(fragmentSpelling (word d a)).length) acc := by
      rw [Nat.add_comm,Nat.add_comm (fragmentSpelling (word d b)).length]; exact ha
    split
    · cases r
      · apply ia n acc na
        cases acc <;> simp only [OK,fragmentSpelling] at ha ⊢ <;> first | omega | exact ⟨ha.1,by omega,by omega⟩
      · apply ib n acc nb
        cases acc <;> simp only [OK,fragmentSpelling] at ha ⊢ <;> first | omega | exact ⟨ha.1,by omega,by omega⟩
    · cases r
      · have step := stepG (n:=(word d b).length) (m:=(fragmentSpelling (word d b)).length)
          (kind op) false acc _ (goodN op name _ R hr na) ha
        exact ⟨step.1,ib _ _ nb step.2⟩
      · have step := stepG (n:=(word d a).length) (m:=(fragmentSpelling (word d a)).length)
          (kind op) true acc _ (goodN op name _ R hr nb) hb
        exact ⟨step.1,ia _ _ na step.2⟩

private theorem budget_enough (op : FragmentPass) (rev : Bool) (R n : ℕ)
    (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (t : Bin)
    (h : Budget R name (word decode t)) :
    enough (kind op) rev R (groups rev (fun a => numeric op name (word decode a)) t n) none := by
  have pos : 0 < (word decode t).length := by
    clear h
    induction t with
    | tip => simp [word]
    | fork _ a b ia ib => simp only [word,List.length_append]; omega
  exact enoughG op rev R decode name (lt_of_le_of_lt pos h.count) t n none h.names ⟨h.count,h.raw⟩

end DynApproxIdx.Main.NativeContextRead
open DynApproxIdx.Main DynApproxIdx.Main.NativeContextRead
open NativeParseInfo SignatureArena
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private abbrev W := List ParseSymbol
private def joinW (r : Bool) (a b : W) := if r then b++a else a++b
private theorem lenW (d : ℕ → ParseSymbol) (t : Bin) : (word d t).length = size t := by
  induction t <;> simp_all [word,size]

private theorem foldW (d : ℕ → ParseSymbol) (r : Bool) (t : Bin) (n : ℕ) (a : W) :
    (groups r (word d) t n).foldl (joinW r) a = joinW r a (slice r (word d t) n) := by
  induction t generalizing n a with
  | tip x y =>
    cases r <;> cases n <;> simp [groups,word,slice,joinW]
  | fork z x y ih jh =>
    rw [groups]
    split
    · subst n; cases r <;> simp [slice,joinW]
    split
    · rename_i h
      have k : (word d (.fork z x y)).length ≤ n := by rwa [lenW]
      cases r <;> simp [slice,Nat.sub_eq_zero_of_le k,List.take_of_length_le k]
    rename_i h
    rw [size] at h
    rw [word]
    cases r <;> simp only [first,Bool.false_eq_true,if_false,if_true] at *
    · split
      · rename_i u
        rw [ih]
        simp [slice,List.take_append_of_le_length (show n ≤ (word d x).length by rwa [lenW])]
      · rename_i u
        rw [List.foldl_cons,jh]
        simp [slice,List.take_append_of_le_length, List.take_append, List.take_of_length_le (show (word d x).length ≤ n by rw [lenW];omega),lenW,joinW]
    · split
      · rename_i u
        rw [jh]
        simp only [slice,if_true,List.length_append,lenW]
        rw [show size x + size y - n = (word d x).length + (size y - n) by rw [lenW];omega,List.drop_append,Nat.add_sub_cancel_left,List.drop_eq_nil_of_le (Nat.le_add_right (word d x).length (size y - n)),List.nil_append]
      · rename_i u
        rw [List.foldl_cons,ih]
        simp only [slice,if_true,List.length_append,lenW,joinW]
        rw [List.drop_append_of_le_length (by rw [lenW];omega),show size x + size y - n = size x - (n-size y) by omega,List.append_assoc]
private theorem mapG {α : Type} (f : Bin → α) (r : Bool) (t : Bin) (n : ℕ) :
    groups r f t n = (groups r id t n).map f := by
  induction t generalizing n with
  | tip => simp [groups];split <;> simp
  | fork z x y ih jh =>
    rw [groups,groups]
    cases r <;> simp [first,ih,jh,apply_ite List.map] <;> split_ifs <;> simp

private theorem nonemptyW (d : ℕ → ParseSymbol) (t : Bin) : word d t ≠ [] := by
  induction t <;> simp_all [word]

private theorem subs (d : ℕ → ParseSymbol) (r : Bool) (ts : List Bin) (a : W) :
    ∀ u ∈ a, u ∈ (ts.map (word d)).foldl (joinW r) a := by
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih =>
    intro u h
    simp only [List.map_cons,List.foldl_cons]
    apply ih
    cases r <;> simp [joinW,h]

private def Faith (name : ParseSymbol → ℕ) (xs : W) :=
  ∀ u ∈ xs, ∀ v ∈ xs, name u = name v → u = v
private def Comb := ∀ (op : FragmentPass) (name : ParseSymbol → ℕ) (a b : W),
  a ≠ [] → b ≠ [] → Faith name (a++b) →
  combine (kind op) (numeric op name a) (numeric op name b) = numeric op name (a++b)

private theorem foldN (comb : Comb) (op : FragmentPass) (name : ParseSymbol → ℕ)
    (d : ℕ → ParseSymbol) (r : Bool) (ts : List Bin) (a : W)
    (h : Faith name ((ts.map (word d)).foldl (joinW r) a)) :
    result (kind op) r (ts.map (fun t => numeric op name (word d t))) (optionalSummary op name a) =
    optionalSummary op name ((ts.map (word d)).foldl (joinW r) a) := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    simp only [result,List.map_cons,List.foldl_cons] at *
    have hf : Faith name (joinW r a (word d t)) :=
      fun u hu v hv => h u (subs d r ts _ u hu) v (subs d r ts _ v hv)
    rw [← ih _ h]
    have nt := nonemptyW d t
    by_cases e : a = []
    · subst a; cases r <;> simp [optionalSummary,add,joinW,nt]
    cases r <;> simp [optionalSummary,add,joinW,first,e,nt] at hf ⊢
    all_goals first | rw [comb op name _ _ e nt hf] | rw [comb op name _ _ nt e hf]
private theorem headRun (x : ParseSymbol) (xs : W) :
    ∃ n ys, parseRuns (x::xs) = (x,n)::ys := by
  rw [parseRuns]
  split
  · exact ⟨1,[],rfl⟩
  · split <;> exact ⟨_,_,rfl⟩

private theorem adj (op : FragmentPass) (x y : ParseSymbol) (xs : W) :
    (op.apply (x::y::xs)).length =
      fragmentChildStep op (some x) y + (op.apply (y::xs)).length := by
  cases op with
  | runs =>
    obtain ⟨n,ys,e⟩ := headRun y xs
    simp only [FragmentPass.apply,runLevel,List.length_map,parseRuns.eq_2 x _,e,fragmentChildStep]
    split <;> simp <;> omega
  | half L =>
    simp only [FragmentPass.apply,halfLevel.eq_3 L x y xs,fragmentChildStep]
    split
    · rename_i h
      cases xs with
      | nil => simp [halfLevel]
      | cons z zs => simp [halfLevel.eq_3 L y z zs,h.2]
    · simp [Nat.add_comm]

private theorem parents (op : FragmentPass) (x y : ParseSymbol) (a b : W) :
    (op.apply (x::a ++ y::b)).length =
      (op.apply (x::a)).length + (op.apply (y::b)).length -
        (1-fragmentChildStep op (x::a).getLast? y) := by
  induction a generalizing x with
  | nil =>
    rw [List.cons_append,List.nil_append,adj]
    cases op <;> simp [FragmentPass.apply,runLevel,parseRuns,halfLevel,fragmentChildStep] <;> split <;> omega
  | cons z zs ih =>
    rw [List.cons_append,List.cons_append,adj,adj op x z zs]
    have e := ih z
    rw [List.cons_append] at e
    rw [List.getLast?_cons_cons]
    have pos : 0 < (op.apply (y::b)).length := by
      cases op with
      | runs => obtain ⟨n,l,h⟩ := headRun y b; simp [FragmentPass.apply,runLevel,h]
      | half L => cases b <;> simp [FragmentPass.apply,halfLevel] <;> split <;> simp
    omega
open DynApproxIdx.Main.MeasuredParseEndpoints (runPrefix)
private theorem leading (a b : W) (ha : a ≠ []) (hb : b ≠ []) :
    runPrefix (a++b) =
      if runPrefix a=a.length ∧ a.head?=b.head? then a.length+runPrefix b else runPrefix a := by
  have h : (a++b).head? = a.head? := by cases a <;> simp_all
  unfold runPrefix
  rw [h,List.takeWhile_append]
  split
  · rename_i e
    by_cases he : a.head? = b.head?
    · rw [if_pos ⟨e,he⟩,List.length_append,he]
    · cases b with
      | nil => contradiction
      | cons y ys =>
        have g : some y ≠ a.head? := Ne.symm he
        simp [List.takeWhile,g,e,Ne.symm g]
  · rename_i e; simp [e]
private theorem numeric_append : Comb := by
  intro op name a b ha hb hf
  have lead := leading a b ha hb
  have trail := leading b.reverse a.reverse (by simpa) (by simpa)
  rw [List.head?_reverse,List.head?_reverse,List.length_reverse] at trail
  have eh : (a++b).head? = a.head? := by cases a <;> simp_all
  have el : (a++b).getLast? = b.getLast? := by
    rw [List.getLast?_append,List.getLast?_eq_getLast hb];rfl
  have ep : (op.apply (a++b)).length = (op.apply a).length + (op.apply b).length -
      (1-fragmentChildStep op a.getLast? (b.head hb)) := by
    cases a <;> cases b <;> try contradiction
    exact parents op _ _ _ _
  have eq (x y : ParseSymbol) (hx : x ∈ a++b) (hy : y ∈ a++b) :
      name x = name y ↔ x=y := ⟨hf x hx y hy,congrArg name⟩
  have ef := eq (a.head ha) (b.head hb) (by simp [List.head_mem]) (by simp [List.head_mem])
  have et := eq (b.getLast hb) (a.getLast ha) (by simp [List.getLast_mem]) (by simp [List.getLast_mem])
  have ex := eq (a.getLast ha) (b.head hb) (by simp [List.getLast_mem]) (by simp [List.head_mem])
  have er : rebate (kind op) (numeric op name a) (numeric op name b) =
      1-fragmentChildStep op a.getLast? (b.head hb) := by
    cases op <;> simp [rebate,kind,numeric,NativeParseInfo.encode,MeasuredParseEndpoints.info,
      List.getLast?_eq_getLast ha,List.head?_eq_head hb,fragmentChildStep,flag,ex] <;>
      split_ifs <;> simp_all
  unfold combine
  rw [er]
  simp only [numeric,NativeParseInfo.encode,MeasuredParseEndpoints.info,eh,el,ep,List.reverse_append,lead,trail,
    List.length_append,fragmentSpelling,List.flatMap_append,List.head?_eq_head ha,List.head?_eq_head hb,
    List.getLast?_eq_getLast ha,List.getLast?_eq_getLast hb]
  simp [ef,et]
theorem solution (machine : NativeContextReadSpec) : SemanticContextReadSpec := by
  have comb := numeric_append
  intro op r R C q p n d name t s hq hR hn c j k i z tree b
  have fold := foldN comb op name d r (groups r id t n) []
  rw [← mapG,← mapG,foldW] at fold
  have eq : joinW r [] (slice r (word d t) n) = slice r (word d t) n := by
    cases r <;> simp [joinW]
  rw [eq] at fold
  have hf : Faith name (slice r (word d t) n) := by
    have sub : ∀ u ∈ slice r (word d t) n, u ∈ word d t := by
      cases r <;> simp only [slice,Bool.false_eq_true,if_false,if_true]
      · exact fun _ h => List.mem_of_mem_take h
      · exact fun _ h => List.mem_of_mem_drop h
    exact fun u hu v hv => b.faithful u (sub u hu) v (sub v hv)
  have e := fold hf
  have proof := machine.1 (kind op) r R C q p n _ t s none hq hR hn c j k i tree z
    (budget_enough op r R n d name t b)
  change result _ _ _ none = _ at e
  rw [e] at proof
  exact proof
