-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_canonical_fragment_keys
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:12:12.201186+00:00
-- url     : https://prove2.me/submissions/65901eb5-1f9c-47ad-a771-4d3596693f88

import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Theorems.hex_ac.hex_a1.Thm_DynApproxIdx_Main_indexed_fragment_level
import Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
open DynApproxIdx.Main IndexedFragmentKeys
private abbrev W := List ParseSymbol
private def boundary (ok : ParseSymbol → ParseSymbol → Prop) (a b : W) :=
  ∀ x∈a.getLast?,∀ y∈b.head?,ok x y

private theorem shortened {ok : ParseSymbol → ParseSymbol → Prop} {x : ParseSymbol}
    {a b : W} (h : boundary ok (x::a) b) : boundary ok a b := by
  cases a with
  | nil => simp [boundary]
  | cons y ys => simpa [boundary] using h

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

private theorem stable_rows (p s : W) (h : boundary (· ≠ ·) p s) :
    parseRuns (p++s)=parseRuns p ++ parseRuns s := by
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases s with
      | nil => rfl
      | cons y ys =>
        obtain ⟨n,r,eq⟩ := rows_cons y ys
        have hn : x≠y := h x (by simp) y (by simp)
        change parseRuns (x::y::ys) = (x,1)::parseRuns (y::ys)
        rw [elem_rows x _ eq,if_neg hn,eq]
    | cons y ys =>
      have recEq := ih (shortened h)
      obtain ⟨n,r,eq⟩ := rows_cons y ys
      rw [eq] at recEq
      rw [List.cons_append,elem_rows x _ recEq,elem_rows x _ eq]
      by_cases hn : x=y <;> simp [hn]

private theorem stable_run (p s : W) (h : boundary (· ≠ ·) p s) :
    runLevel (p++s)=runLevel p ++ runLevel s := by simp [runLevel,stable_rows p s h]

private def halfSafe (left : Finset ParseSymbol) (x y : ParseSymbol) : Prop :=
  ¬ (x∈left ∧ y∉left)

private theorem stable_half (L : Finset ParseSymbol) (a b : W)
    (h : boundary (halfSafe L) a b) :
    halfLevel L (a++b) = halfLevel L a ++ halfLevel L b := by
  induction a using halfLevel.induct L with
  | case1 => simp [halfLevel]
  | case2 x =>
    cases b with
    | nil => simp [halfLevel]
    | cons y ys =>
      have miss := h x (by simp) y (by simp)
      change ¬ (x ∈ L ∧ y ∉ L) at miss
      change halfLevel L (x::y::ys) = x::halfLevel L (y::ys)
      rw [halfLevel,if_neg miss]
  | case3 x y xs hit ih =>
    have rr := ih (shortened (shortened h))
    rw [List.cons_append,List.cons_append,halfLevel,if_pos hit]
    conv_rhs => rw [halfLevel,if_pos hit,List.cons_append]
    rw [rr]
  | case4 x y xs miss ih =>
    have rr := ih (shortened h)
    rw [List.cons_append,List.cons_append,halfLevel,if_neg miss]
    conv_rhs => rw [halfLevel,if_neg miss,List.cons_append]
    rw [←List.cons_append,rr]


private def passEdge : FragmentPass → ParseSymbol → ParseSymbol → Prop
  | .runs => (· ≠ ·)
  | .half L => halfSafe L

private theorem stable_pass (f : FragmentPass) (a b : W)
    (h : boundary (passEdge f) a b) : f.apply (a++b)=f.apply a++f.apply b := by
  cases f with
  | runs => exact stable_run _ _ h
  | half L => exact stable_half _ _ _ h

private theorem initial_spec (x : ParseSymbol) (s : W) :
    s=List.replicate (takeInitial x s).1 x ++ (takeInitial x s).2 ∧
    ∀ y∈(takeInitial x s).2.head?, x≠y := by
  induction s with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · subst y
      simp only [takeInitial,if_true,List.replicate_succ,List.cons_append]
      exact ⟨congrArg (x::·) ih.1,ih.2⟩
    · simp [takeInitial,h]

private def directed (op : FragmentPass) (rev : Bool) (x y : ParseSymbol) : Prop :=
  if rev then passEdge op y x else passEdge op x y

private theorem clip_spec (op : FragmentPass) (rev : Bool) (s : W) :
    let z := clipFragmentEnd op rev s
    s=rowTokens z.1++z.2 ∧ (∀ r∈z.1,0 < r.2) ∧
    ∀ env : W, boundary (directed op rev) (env++rowTokens z.1) z.2 := by
  cases s with
  | nil => simp [clipFragmentEnd,rowTokens,boundary]
  | cons x xs =>
    cases op with
    | runs =>
      obtain ⟨eq,marks⟩ := initial_spec x xs
      simp only [clipFragmentEnd,rowTokens,Option.mem_some_iff,List.replicate_succ,List.cons_append]
      refine ⟨congrArg (x::·) eq,fun _ e => e ▸ Nat.zero_lt_succ _,?_⟩
      intro env a ha b hb
      have ex : x=a := by
        change a∈(env++List.replicate ((takeInitial x xs).1+1) x).getLast? at ha
        simpa [List.getLast?_append,List.getLast?_replicate] using ha
      subst a
      cases rev with
      | false => exact marks b hb
      | true => exact (marks b hb).symm
    | half L =>
      cases rev <;> by_cases real : x∈L
      · simp only [clipFragmentEnd,real,not_true_eq_false,decide_false,Bool.false_eq_true,
          if_false,rowTokens,List.nil_append,Option.not_mem_none,forall_false,implies_true,
          true_and,List.append_nil]
        intro env a ha b hb h
        have eq : x=b := by simpa using hb
        exact h.2 (eq ▸ real)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=a := by simpa [List.getLast?_append] using ha
        exact real (eq.symm ▸ h.1)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=a := by simpa [List.getLast?_append] using ha
        exact h.2 (eq ▸ real)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=b := by simpa using hb
        exact real (eq.symm ▸ h.1)

private theorem row_rev (r : Option FragmentRow) : (rowTokens r).reverse=rowTokens r := by
  cases r with
  | none => rfl
  | some v => cases v; simp [rowTokens]

private theorem cut_spec (op : FragmentPass) (s : W) :
    let z := fragmentCut op s
    s=rowTokens z.left++z.middle++rowTokens z.right ∧
      (∀ r∈z.left, 0 < r.2) ∧ (∀ r∈z.right, 0 < r.2) ∧
      (∀ a b : W, z.middle≠[] →
        op.apply (a++s++b)=op.apply (a++rowTokens z.left)++op.apply z.middle++
          op.apply (rowTokens z.right++b)) := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have hl := clip_spec op false s
      have hr := clip_spec op true t.reverse
      simp only [el,er] at hl hr
      have teq : t=m.reverse++rowTokens r := by
        simpa only [List.reverse_reverse,List.reverse_append,row_rev] using congrArg List.reverse hr.1
      have seq : s=rowTokens l++m.reverse++rowTokens r := by rw [hl.1,teq,List.append_assoc]
      simp only [fragmentCut,el,er]
      refine ⟨seq,hl.2.1,hr.2.1,?_⟩
      intro a b keep
      have gl : boundary (passEdge op) (a++rowTokens l) (m.reverse++rowTokens r++b) := by
        have old := hl.2.2 a
        rw [teq] at old
        change boundary (passEdge op) _ _ at old
        cases em : m.reverse with
        | nil => exact False.elim (keep em)
        | cons h n => simpa [boundary,em] using old
      have gr : boundary (passEdge op) m.reverse (rowTokens r++b) := by
        have old := hr.2.2 b.reverse
        intro x hx y hy
        have hy' : y∈(b.reverse++rowTokens r).getLast? := by
          have re : (rowTokens r++b).reverse=b.reverse++rowTokens r := by simp [row_rev]
          rwa [←re,List.getLast?_reverse]
        exact old _ hy' _ (by simpa using hx)
      have e1 := stable_pass op (a++rowTokens l) (m.reverse++rowTokens r++b) gl
      have e2 := stable_pass op m.reverse (rowTokens r++b) gr
      rw [seq]
      simpa [List.append_assoc] using e1.trans (by simpa [List.append_assoc] using congrArg (op.apply (a++rowTokens l)++·) e2)

private theorem apply_empty (op : FragmentPass) (s : W) : op.apply s=[] ↔ s=[] := by
  cases op with
  | runs =>
    cases s with
    | nil => simp [FragmentPass.apply,runLevel,parseRuns]
    | cons x xs =>
      obtain ⟨n,r,en⟩ := rows_cons x xs
      simp [FragmentPass.apply,runLevel,en]
  | half L =>
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 x => simp [FragmentPass.apply,halfLevel]
    | case3 _ _ _ hit _ => simp [FragmentPass.apply,halfLevel,hit]
    | case4 _ _ _ miss _ => simp [FragmentPass.apply,halfLevel,miss]


private theorem initial_cap (x : ParseSymbol) (p q : W) :
    (takeInitial x p).1=min p.length (takeInitial x (p++q)).1 := by
  induction p with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · simp only [takeInitial,if_pos h,List.cons_append,List.length_cons]
      omega
    · simp [takeInitial,h]

private theorem hold_cap (op : FragmentPass) (rev : Bool) (p q : W) :
    fragmentHold op rev p=min p.length (fragmentHold op rev (p++q)) := by
  cases p with
  | nil => simp [fragmentHold,clipFragmentEnd,rowTokens]
  | cons x xs =>
    cases op with
    | runs =>
      have eq := initial_cap x xs q
      simp only [fragmentHold,List.cons_append,clipFragmentEnd,rowTokens,List.length_replicate,List.length_cons]
      omega
    | half L => cases rev <;> by_cases mem : x∈L <;>
        simp [fragmentHold,clipFragmentEnd,mem,rowTokens]

private theorem raw_cuts (op : FragmentPass) (a s b : W) :
    let z := fragmentCut op s
    let lo := a.length+fragmentHold op false (s++b)
    let hi := a.length+s.length-fragmentHold op true (a++s).reverse
    (z.middle=[] → hi≤lo) ∧ (z.middle ≠ [] →
       lo=(a++rowTokens z.left).length ∧ hi=(a++rowTokens z.left++z.middle).length) := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have lt := (clip_spec op false s).1
      simp only [el] at lt
      have rt := (clip_spec op true t.reverse).1
      simp only [er] at rt
      have al := hold_cap op false s b
      change (rowTokens (clipFragmentEnd op false s).1).length = _ at al
      rw [el] at al
      have ar := hold_cap op true t.reverse ((rowTokens l).reverse++a.reverse)
      change (rowTokens (clipFragmentEnd op true t.reverse).1).length = _ at ar
      rw [er] at ar
      have hrev : (a++s).reverse=t.reverse++((rowTokens l).reverse++a.reverse) := by
        rw [lt]; simp [List.reverse_append,List.append_assoc]
      rw [←hrev] at ar
      have tl := congrArg List.length lt
      have tr := congrArg List.length rt
      simp only [List.length_append,List.length_reverse] at ar tl tr
      simp only [fragmentCut,el,er,List.length_append,List.length_reverse]
      simp only [] at al ar
      constructor
      · intro emp
        have e0 := congrArg List.length emp
        simp only [List.length_reverse,List.length_nil] at e0
        omega
      · intro ne
        have pos : 0 < m.length := by simpa [List.length_pos_iff] using ne
        constructor <;> omega

private theorem join_run_len (a b : List ParseRunRow) :
    a.length ≤ (closeParseCursor (joinRunEnds a b)).length := by
  cases a with
  | nil => simp
  | cons x xs =>
    cases b with
    | nil => simp [closeParseCursor,joinRunEnds,prependRunRow]
    | cons y ys => by_cases same : x.1=y.1 <;>
        simp [closeParseCursor,joinRunEnds,prependRunRow,same]

private theorem join_half_len (L : Finset ParseSymbol) (x y : Option ParseSymbol) (a b : W) :
    a.length ≤ (closeParseCursor (joinHalfEnds L x y a b)).length := by
  cases a with
  | nil => simp
  | cons p ps =>
    cases b with
    | nil => simp [closeParseCursor,joinHalfEnds]
    | cons q qs =>
      cases x with
      | none => simp [closeParseCursor,joinHalfEnds]
      | some x =>
        cases y with
        | none => simp [closeParseCursor,joinHalfEnds]
        | some y => by_cases hit : x∈L ∧ y∉L <;>
            simp [closeParseCursor,joinHalfEnds,hit]

private theorem append_mono (op : FragmentPass) (p q : W) :
    (op.apply p).length≤(op.apply (p++q)).length := by
  cases op with
  | runs =>
    have h := join_run_len (parseRuns p).reverse (parseRuns q)
    simpa [FragmentPass.apply,runLevel,recompression_boundary_join.1] using h
  | half L =>
    have h := join_half_len L p.getLast? q.head? (halfLevel L p).reverse (halfLevel L q)
    simpa [FragmentPass.apply,recompression_boundary_join.2.1] using h

private theorem prefix_mono (op : FragmentPass) (w : W) {a b : ℕ} (h : a≤b) :
    (op.apply (w.take a)).length ≤ (op.apply (w.take b)).length := by
  have j := append_mono op ((w.take b).take a) ((w.take b).drop a)
  rw [List.take_append_drop] at j
  simpa [List.take_take,Nat.min_eq_left h] using j

private theorem stable_middle (op : FragmentPass) (a s : W) (keep : (fragmentCut op s).middle≠[]) :
    let z := fragmentCut op s
    op.apply ((a++rowTokens z.left)++z.middle)=op.apply (a++rowTokens z.left)++op.apply z.middle := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have old := (clip_spec op false s).2.2 a
      simp only [el] at old
      have hs := (clip_spec op true t.reverse).1
      simp only [er] at hs
      have teq : t=m.reverse++rowTokens r := by
        simpa [row_rev] using congrArg List.reverse hs
      rw [teq] at old
      simp only [fragmentCut,el,er] at keep ⊢
      apply stable_pass
      change boundary (passEdge op) (a++rowTokens l) (m.reverse++rowTokens r) at old
      cases e : m.reverse with
      | nil => exact False.elim (keep e)
      | cons x xs => simpa [e,boundary] using old

private theorem cut_interval (op : FragmentPass) (a s b : W) :
    let whole := a++s++b
    let x := lookupLeftCut op whole a.length
    let y := lookupRightCut op whole (a.length+s.length)
    retainedFragment op s=layerSlice (op.apply whole) x y ∧
      (x<y ↔ retainedFragment op s≠[]) ∧ y≤(op.apply whole).length := by
  let w := a++s++b
  let lo := a.length+fragmentHold op false (s++b)
  let hi := a.length+s.length-fragmentHold op true (a++s).reverse
  let z := fragmentCut op s
  have lb : lookupLeftCut op w a.length=(op.apply (w.take lo)).length := by
    simp [lookupLeftCut,w,lo,List.append_assoc]
  have ub : lookupRightCut op w (a.length+s.length)=(op.apply (w.take hi)).length := by
    have E : w.take (a.length+s.length)=a++s := by
      rw [←List.length_append]; exact List.take_left
    simp only [lookupRightCut,hi,E]
  change _=layerSlice (op.apply w) _ _ ∧ _
  rw [lb,ub]
  have top := append_mono op (w.take hi) (w.drop hi)
  rw [List.take_append_drop] at top
  refine ⟨?_,?_,top⟩
  all_goals
    by_cases gone : z.middle=[]
    · have hraw := (raw_cuts op a s b).1 gone
      have le : (op.apply (w.take hi)).length ≤ (op.apply (w.take lo)).length := prefix_mono op w hraw
      have nil : retainedFragment op s=[] := (apply_empty op _).mpr gone
      first | solve | simp [nil,layerSlice,Nat.sub_eq_zero_of_le le] | simp [nil, Nat.not_lt_of_ge le]
    · obtain ⟨L,R⟩ := (raw_cuts op a s b).2 gone
      change lo=(a++rowTokens z.left).length at L
      change hi=(a++rowTokens z.left++z.middle).length at R
      let A := a++rowTokens z.left
      let C := rowTokens z.right++b
      have form : w=A++z.middle++C := by
        have h := (cut_spec op s).1
        change s=rowTokens z.left++z.middle++rowTokens z.right at h
        simp only [w,A,C,h,List.append_assoc]
      have rawL : w.take lo=A := by
        rw [L,form,List.append_assoc]; exact List.take_left
      have rawR : w.take hi=A++z.middle := by
        rw [R,form]; exact List.take_left
      have pref : op.apply (A++z.middle)=op.apply A++op.apply z.middle := stable_middle _ _ _ gone
      have split : op.apply w=op.apply A++op.apply z.middle++op.apply C := (cut_spec op s).2.2.2 a b gone
      have pos : 0 < (op.apply z.middle).length :=
        List.length_pos_iff.mpr (fun n => gone ((apply_empty op _).mp n))
      rw [rawL,rawR,pref,List.length_append]
      first
        | rw [split,List.append_assoc]; simp [retainedFragment,layerSlice,z]
        | exact ⟨fun _ n => gone ((apply_empty op _).mp n),fun _ => by omega⟩
private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private theorem run_len (s : W) : (runLevel s).length ≤ s.length := by
  simp only [runLevel,List.length_map]
  induction s with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    rw [rows_length]
    split <;> simp <;> omega

private theorem half_len (L : Finset ParseSymbol) (s : W) :
    (halfLevel L s).length ≤ s.length := by
  induction s using halfLevel.induct L with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y xs hit ih =>
    rw [halfLevel,if_pos hit]
    simp only [List.length_cons]
    omega
  | case4 x y xs miss ih =>
    rw [halfLevel,if_neg miss]
    simp only [List.length_cons] at *
    omega


private theorem pass_shrinks (op : FragmentPass) (s : W) : (op.apply s).length ≤ s.length := by
  cases op with
  | runs => exact run_len _
  | half L => exact half_len _ _

private theorem at_interval (op : FragmentPass) (w : W) (l r : ℕ) (hl : l≤r) (hr : r≤w.length) :
    let x := lookupLeftCut op w l
    let y := lookupRightCut op w r
    retainedFragment op (layerSlice w l r)=layerSlice (op.apply w) x y ∧
      (x<y ↔ retainedFragment op (layerSlice w l r)≠[]) ∧ y≤(op.apply w).length := by
  let a := w.take l
  let s := layerSlice w l r
  let b := w.drop r
  have la : a.length=l := by simp [a,Nat.min_eq_left (hl.trans hr)]
  have ls : s.length=r-l := by simp [s,layerSlice,Nat.min_eq_left (Nat.sub_le_sub_right hr l)]
  have ls' : a.length + s.length=r := by omega
  have form : a++s++b=w := by
    change w.take l++(w.drop l).take (r-l)++w.drop r=w
    rw [←List.take_add,Nat.add_sub_of_le hl,List.take_append_drop]
  have h := cut_interval op a s b
  have e : l+s.length=r := by omega
  simpa only [form,la,e] using h


private theorem cap_row (op : FragmentPass) (rev : Bool) (p q : W) :
    trim p.length (clipFragmentEnd op rev (p++q)).1=(clipFragmentEnd op rev p).1 := by
  cases p with
  | nil => cases h : (clipFragmentEnd op rev q).1 <;> simp [clipFragmentEnd,trim,h]
  | cons x xs =>
    cases op with
    | runs =>
      have cap := initial_cap x xs q
      simp only [List.cons_append,List.length_cons,clipFragmentEnd,trim,Option.bind_some]
      have m : min (xs.length+1) ((takeInitial x (xs++q)).1+1)=(takeInitial x xs).1+1 := by omega
      dsimp only [bind,Option.bind];rw [m];rfl
    | half L =>
      cases rev <;> by_cases h : x∈L <;> simp [clipFragmentEnd,trim,h]

private theorem left_right (op : FragmentPass) (a s b : W) :
    let l := trim s.length (clipFragmentEnd op false (s++b)).1
    let r := trim (s.length-arity l) (clipFragmentEnd op true (a++s).reverse).1
    l=(fragmentCut op s).left ∧ r=(fragmentCut op s).right := by
  rw [cap_row]
  cases eq : clipFragmentEnd op false s with
  | mk l t =>
    have sp := (clip_spec op false s).1
    rw [eq] at sp
    have cnt : (rowTokens l).length=arity l := by cases l <;> simp [rowTokens,arity]
    have lens := congrArg List.length sp
    simp only [List.length_append,cnt] at lens
    have rev : (a++s).reverse=t.reverse++((rowTokens l).reverse++a.reverse) := by
      conv_lhs => rw [sp];simp [List.reverse_append,List.append_assoc]
    simp only [fragmentCut,eq]
    constructor
    · trivial
    · rw [rev,show s.length-arity l=t.reverse.length by simp;omega,cap_row]


private theorem pieces_empty (ops : List FragmentPass) (level : ℕ) : fragmentCover level [] ops=[] := by
  induction ops generalizing level with
  | nil => rfl
  | cons op ops ih =>
    simp [fragmentCover,fragmentCut,clipFragmentEnd,edgePiece,(apply_empty op []).2 rfl,ih]

private theorem query_key (ops : List FragmentPass) (w : W) (l r level : ℕ) (hl : l≤r) (hr : r≤w.length) :
    let z := build w ops
    keyFrom z.top level l r z.rows=fragmentCover level (layerSlice w l r) ops := by
  induction ops generalizing w l r level with
  | nil => simp [build,keyFrom,fragmentCover,layerSlice,Array.toList_extract]
  | cons op ops ih =>
    let s := layerSlice w l r
    let a := w.take l
    let b := w.drop r
    have la : a.length=l := by simp [a,Nat.min_eq_left (hl.trans hr)]
    have ls : s.length=r-l := by simp [s,layerSlice,Nat.min_eq_left (Nat.sub_le_sub_right hr l)]
    have form : a++s++b=w := by
      change w.take l++(w.drop l).take (r-l)++w.drop r=w
      rw [←List.take_add,Nat.add_sub_of_le hl,List.take_append_drop]
    have suffix : w.drop l=s++b := by conv_lhs => rw [←form,←la];simp
    have pref : w.take r=a++s := by
      have n : (a++s).length=r := by simp [la,ls];omega
      rw [←form,←n,List.take_left]
    let z := build (op.apply w) ops
    let x := lookupLeftCut op w l
    let y := lookupRightCut op w r
    have hl' : l<w.length+1 := by omega
    have hr' : r<w.length+1 := by omega
    obtain ⟨retain,live,endok⟩ := at_interval op w l r hl hr
    change retainedFragment op s=layerSlice (op.apply w) x y at retain
    change x<y ↔ retainedFragment op s≠[] at live
    have arms := left_right op a s b
    change _ = _ ∧ _ = _ at arms
    dsimp only [build,keyFrom]
    simp only [makeRow,makeFragmentOracleRow,Array.getElem?_ofFn,hl',hr',dif_pos,Option.join_some,Option.getD_some]
    rw [suffix,pref,←ls]
    rw [arms.1,show trim (s.length-arity (fragmentCut op s).left) (clipFragmentEnd op true (a++s).reverse).1=(fragmentCut op s).right by rw [←arms.1];exact arms.2]
    change edgePiece level _ ++ (if x<y then keyFrom z.top (level+1) x y z.rows else []) ++ edgePiece level _=_
    simp only [fragmentCover]
    by_cases active : x<y
    · rw [if_pos active,ih (op.apply w) x y (level+1) active.le endok,←retain]
      rfl
    · have nil : retainedFragment op s=[] := by simpa only [←not_iff_not,not_not] using live |>.not.mp active
      rw [if_neg active]
      change _=edgePiece level _ ++ fragmentCover (level+1) (retainedFragment op s) ops ++ edgePiece level _
      rw [nil,pieces_empty]
private theorem hold_head (op : FragmentPass) (rev : Bool) (s : W) :
    (fragmentHoldScan op rev s).headD 0=fragmentHold op rev s := by
  induction s with
  | nil => cases op <;> rfl
  | cons x xs ih =>
    cases op with
    | runs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        by_cases e : x=y
        · subst y
          simp [fragmentHoldScan,fragmentHold,clipFragmentEnd,rowTokens,takeInitial] at ih ⊢
          exact ih
        · simp [fragmentHoldScan,fragmentHold,clipFragmentEnd,rowTokens,takeInitial,e,Ne.symm]
    | half L =>
      cases rev <;> by_cases mem : x∈L <;>
        simp [fragmentHoldScan,fragmentHold,clipFragmentEnd,rowTokens,mem]

private theorem hold_scan_at (op : FragmentPass) (rev : Bool) (s : W) (i : ℕ) (h : i≤ s.length) :
    (fragmentHoldScan op rev s)[i]?=some (fragmentHold op rev (s.drop i)) := by
  induction s generalizing i with
  | nil =>
    have : i=0 := by simpa using h
    subst i; rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      have eq := hold_head op rev (x::xs)
      change _=some (fragmentHold op rev (x::xs))
      rw [←eq]; simp [fragmentHoldScan]
    | succ i =>
      have hi : i≤xs.length := by simpa using h
      simpa [fragmentHoldScan] using ih i hi


private theorem descriptor_ok (op : FragmentPass) (rev : Bool) (s : W) :
    descriptor s.head? (fragmentHold op rev s)=(clipFragmentEnd op rev s).1 := by
  cases s with
  | nil => rfl
  | cons x xs =>
    cases op with
    | runs => simp [descriptor,fragmentHold,clipFragmentEnd,rowTokens]
    | half L => cases rev <;> by_cases h : x∈L <;> simp [descriptor,fragmentHold,clipFragmentEnd,rowTokens,h]

private theorem scan_ok (op : FragmentPass) (s : W) : scanRow op s=makeRow op s := by
  dsimp only [scanRow,makeRow]
  rw [(indexed_fragment_level s []).2.2]
  congr 1
  · apply congrArg Array.ofFn;funext i
    have e := hold_scan_at op false s i.val (by omega)
    simp [e]
    simpa [List.head?_drop] using descriptor_ok op false (s.drop i.val)
  · apply congrArg Array.ofFn;funext i
    have e := hold_scan_at op true s.reverse (s.length-i.val) (by simp)
    simp [e]
    have eq : s.reverse.drop (s.length-i.val)=(s.take i.val).reverse := by rw [List.drop_reverse,Nat.sub_sub_self (by omega)]
    rw [←eq];simpa [List.head?_drop] using descriptor_ok op true (s.reverse.drop (s.length-i.val))

private theorem top_size (ops : List FragmentPass) (w : W) :
    (build w ops).top.size=(topLayer w ops).length ∧ (topLayer w ops).length≤w.length := by
  induction ops generalizing w with
  | nil => simp [build,topLayer]
  | cons op ops ih =>
    obtain ⟨eq,le⟩ := ih (op.apply w)
    exact ⟨eq,le.trans (pass_shrinks op w)⟩

private theorem cells_bound (ops : List FragmentPass) (w : W) :
    cells (build w ops) ≤ w.length+4*(w.length+1)*ops.length := by
  induction ops generalizing w with
  | nil => simp [cells,build]
  | cons op ops ih =>
    have step : cells (build w (op::ops))=4*(w.length+1)+cells (build (op.apply w) ops) := by
      simp [cells,build,makeRow,makeFragmentOracleRow];omega
    rw [step]
    have cap := ih (op.apply w)
    have shrink := pass_shrinks op w
    have q := Nat.mul_le_mul_right ops.length (Nat.mul_le_mul_left 4 (Nat.add_le_add_right shrink 1))
    simp only [List.length_cons,Nat.mul_succ] at q cap ⊢
    omega

private theorem key_size (top : Array ParseSymbol) (lv l r : ℕ) (rows : List Row) :
    (keyFrom top lv l r rows).length≤2*rows.length+top.size := by
  induction rows generalizing lv l r with
  | nil => simp [keyFrom]
  | cons row rest ih =>
    have cap (n : ℕ) (x : Option FragmentRow) : (edgePiece n x).length ≤ 1 := by cases x <;> simp [edgePiece]
    simp only [keyFrom,List.length_append,List.length_cons,Nat.mul_succ]
    split <;> (have a := cap lv (trim (r-l) (row.left[l]?.join));have b := cap lv (trim (r-l-arity (trim (r-l) (row.left[l]?.join))) (row.right[r]?.join)))
    · have h := ih (lv+1) (row.cuts.lower[l]?.getD 0) (row.cuts.upper[r]?.getD 0);omega
    · simp;omega

private theorem row_number (w : W) (ops : List FragmentPass) : (build w ops).rows.length = ops.length := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih => simp [build,ih]

theorem solution (w : List ParseSymbol) (ops : List FragmentPass) :
    (∀ l r, l≤r → r≤w.length →
      key (build w ops) l r = fragmentCover 0 (layerSlice w l r) ops) ∧
    (∀ l r, (key (build w ops) l r).length≤2*ops.length+(topLayer w ops).length) ∧
    cells (build w ops) ≤ w.length+4*(w.length+1)*ops.length ∧
    ∀ op, scanRow op w=makeRow op w := by
  refine ⟨fun l r hl hr => query_key ops w l r 0 hl hr,?_,cells_bound ops w,fun op => scan_ok op w⟩
  intro l r;have h := key_size (build w ops).top 0 l r (build w ops).rows
  simpa only [key,row_number,(top_size ops w).1] using h
