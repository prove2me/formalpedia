-- Prove2me | solution 1 for DynApproxIdx.Main.measured_parse_fragment_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:02:41.410228+00:00
-- url     : https://prove2.me/submissions/52c1bf3c-9750-4666-ab96-26ec863673ff

import Definitions.hex_32.hex_99.Def_DynApproxIdx_Main_MeasuredParseEndpoints
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
open DynApproxIdx.Main MeasuredParseEndpoints MeasuredSequence
private abbrev W := List ParseSymbol
private theorem rows_cons (x : ParseSymbol) (s : W) :
    ∃ n r, parseRuns (x::s)=(x,n+1)::r := by
  cases h : parseRuns s with
  | nil => exact ⟨0,[],by simp [parseRuns,h]⟩
  | cons p r =>
    obtain ⟨y,n⟩ := p
    by_cases eq : x=y
    · exact ⟨n,r,by simp [parseRuns,h,eq]⟩
    · exact ⟨0,(y,n)::r,by simp [parseRuns,h,eq]⟩

private theorem elem_rows (x : ParseSymbol) (s : W) {y n r}
    (eq : parseRuns s = (y,n)::r) :
    parseRuns (x::s) = if x=y then (x,n+1)::r else (x,1)::(y,n)::r := by
  rw [parseRuns,eq]

private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private def groupCount (op : FragmentPass) (prev : Option ParseSymbol) : W → ℕ
  | [] => 0
  | x::xs => fragmentChildStep op prev x+groupCount op (some x) xs

private theorem right_new (L : Finset ParseSymbol) (x : ParseSymbol) (h : x∉L) (s : W) :
    groupCount (.half L) (some x) s=groupCount (.half L) none s := by
  cases s <;> simp [groupCount,fragmentChildStep,h]

private theorem count_correct (op : FragmentPass) (s : W) :
    (op.apply s).length=groupCount op none s := by
  cases op with
  | runs =>
    change (runLevel s).length=_
    simp only [runLevel,List.length_map]
    induction s with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [rows_length,ih]
        by_cases e : x=y <;> simp [groupCount,fragmentChildStep,e,Ne.symm, Nat.add_comm]
  | half L =>
    change (halfLevel L s).length=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 x => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit,List.length_cons,ih]
      simp [groupCount,fragmentChildStep,hit,right_new L y hit.2,Nat.add_comm]
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss,List.length_cons,ih]
      simp [groupCount,fragmentChildStep,miss,Nat.add_comm]

private theorem gc_append (op : FragmentPass) (prev : Option ParseSymbol) (x y : W) :
    groupCount op prev (x++y)=groupCount op prev x+groupCount op (x.getLast?.orElse (fun _ => prev)) y := by
  induction x generalizing prev with
  | nil => simp [groupCount]
  | cons a xs ih =>
    cases xs with
    | nil => simp [groupCount]
    | cons b bs =>
      rw [List.cons_append,groupCount,ih]
      simp only [groupCount,List.getLast?_cons_cons,Nat.add_assoc]
      cases bs with
      | nil => simp
      | cons c cs => simp [List.getLast?_cons]
private theorem rebate_add (op : FragmentPass) (a b : W) :
    (op.apply (a++b)).length=(op.apply a).length+(op.apply b).length-rebate op a.getLast? b.head? := by
  rw [count_correct,count_correct,count_correct,gc_append]
  cases b with
  | nil => simp [groupCount,rebate]
  | cons y ys =>
    cases h : a.getLast? with
    | none => simp [groupCount,rebate,h]
    | some x =>
      cases op with
      | runs => by_cases eq : x=y <;> simp [groupCount,fragmentChildStep,rebate,eq] <;> omega
      | half L => by_cases pair : x∈L ∧ y∉L <;> simp [groupCount,fragmentChildStep,rebate,pair] <;> omega
private theorem initial_append (a b : W) (ha : a≠[]) (hb : b≠[]) :
    runPrefix (a++b)=if runPrefix a=a.length ∧ a.head?=b.head? then a.length+runPrefix b else runPrefix a := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      unfold runPrefix
      simp only [List.head?_cons,List.cons_append]
      change (List.takeWhile _ ((x::xs)++y::ys)).length=_
      rw [List.takeWhile_append]
      simp only [Option.some.injEq,List.takeWhile_cons,decide_true,ite_true,List.length_cons,Nat.add_right_cancel_iff]
      by_cases h : (xs.takeWhile (fun z => decide (z=x))).length=xs.length
      · by_cases eq : x=y
        · subst y;simp [h,List.takeWhile_cons];omega
        · simp [eq,Ne.symm eq,h,List.takeWhile_cons]
      · simp [h]
private theorem lastRev (s : W) : s.reverse.head?=s.getLast? := by simp
private theorem append_info (op : FragmentPass) (a b : W) : info op (a++b)=combine op (info op a) (info op b) := by
  by_cases ha : a=[]
  · subst a;simp [info,combine]
  by_cases hb : b=[]
  · subst b;simp [info,combine,ha]
  have aa : a.length≠0 := by simpa using ha
  have bb : b.length≠0 := by simpa using hb
  have hd : (a++b).head?=a.head? := by cases a <;> simp_all
  have tl : (a++b).getLast?=b.getLast? := by
    rw [←lastRev,List.reverse_append];cases g : b.reverse with
    | nil => simp_all
    | cons x xs => rw [←lastRev b,g];rfl
  simp only [info,combine,aa,bb,ite_false,List.length_append,fragmentSpelling,List.flatMap_append,
    rebate_add,hd,tl,initial_append a b ha hb,List.reverse_append,
    initial_append b.reverse a.reverse (by simpa) (by simpa),List.length_reverse,lastRev]
  congr 1 <;> split <;> split <;> grind
private theorem initial_count (x : ParseSymbol) (s : W) :
    (takeInitial x s).1=(s.takeWhile (fun z => decide (some z=some x))).length := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x=y
    · subst y;simpa [takeInitial,List.takeWhile_cons] using ih
    · simp [takeInitial,h,Ne.symm h,List.takeWhile_cons]
private theorem desc_left (op : FragmentPass) (s : W) :
    descriptor op false (info op s)=(clipFragmentEnd op false s).1 := by
  cases s with
  | nil => simp [descriptor,info,clipFragmentEnd]
  | cons x xs =>
    cases op with
    | runs => simp [descriptor,info,clipFragmentEnd,runPrefix,initial_count,List.takeWhile_cons]
    | half L => by_cases h : x∈L <;> simp [descriptor,info,clipFragmentEnd,h]
private theorem desc_right (op : FragmentPass) (s : W) :
    descriptor op true (info op s)=(clipFragmentEnd op true s.reverse).1 := by
  rw [←List.reverse_reverse s]
  generalize s.reverse = z
  simp only [List.reverse_reverse]
  cases z with
  | nil => simp [descriptor,info,clipFragmentEnd]
  | cons x xs =>
    cases op with
    | runs => simp [descriptor,info,clipFragmentEnd,runPrefix,initial_count,List.takeWhile_cons]
    | half L => by_cases h : x∈L <;> simp [descriptor,info,clipFragmentEnd,h]
private theorem arity_hold (op : FragmentPass) (rev : Bool) (x : W) :
    IndexedFragmentKeys.arity (clipFragmentEnd op rev x).1=fragmentHold op rev x := by
  unfold fragmentHold;cases h : (clipFragmentEnd op rev x).1 <;> simp [IndexedFragmentKeys.arity,rowTokens]
private abbrev configured (op : FragmentPass) := measured_sequence_splice ParseSymbol Info (ops op) (info op) (fun _ => rfl) (append_info op)
private theorem get_info (op : FragmentPass) (t : Seq ParseSymbol Info) (sound : Sound (ops op) t) :
    get t=info op (flatten t) := by
  cases t with
  | none => cases op <;> rfl
  | some t =>
    simpa [MeasuredParseEndpoints.get,measured,flatten] using ((configured op).2 t.height t (sound t rfl)).1
private theorem split_info (op : FragmentPass) (t : Seq ParseSymbol Info) (sound : Sound (ops op) t) (i : ℕ) :
    get (divide (ops op) t i).1=info op ((flatten t).take i) ∧
    get (divide (ops op) t i).2=info op ((flatten t).drop i) := by
  cases t with
  | none => simpa [divide,flatten] using And.intro (get_info op none (by simp [Sound])) (get_info op none (by simp [Sound]))
  | some t =>
    have hp := (((configured op).2 t.height t (sound t rfl)).2.2.2.2.2 i)
    simp only [divide]
    rw [get_info _ _ hp.1,get_info _ _ hp.2.1,hp.2.2.1,hp.2.2.2.1]
    simp [flatten]
theorem solution (op : FragmentPass) (t : Seq ParseSymbol Info) (sound : Sound (ops op) t) (i : ℕ) :
    let s := flatten t
    let l := left op t i
    let r := right op t i
    l=((clipFragmentEnd op false (s.drop i)).1,lookupLeftCut op s i) ∧
    r=((clipFragmentEnd op true (s.take i).reverse).1,lookupRightCut op s i) ∧
    (∀ a b, info op (a++b)=combine op (info op a) (info op b)) ∧
    get t=info op s ∧ get (divide (ops op) t i).1=info op (s.take i) ∧
    get (divide (ops op) t i).2=info op (s.drop i) ∧
    (∀ x, descriptor op false (info op x)=(clipFragmentEnd op false x).1 ∧
      descriptor op true (info op x)=(clipFragmentEnd op true x.reverse).1) := by
  intro s l r
  have L (j : ℕ) := (split_info op t sound j).1
  have R (j : ℕ) := (split_info op t sound j).2
  refine ⟨?_,?_,append_info op,get_info op t sound,L i,R i,fun x => ⟨desc_left op x,desc_right op x⟩⟩
  · simp only [l,left,L,R,desc_left,arity_hold,lookupLeftCut,s];rfl
  · simp only [r,right,L,R,desc_right,arity_hold,lookupRightCut,s];rfl
