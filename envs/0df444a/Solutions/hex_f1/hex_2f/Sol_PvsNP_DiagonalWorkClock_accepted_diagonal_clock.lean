-- Prove2me | solution 1 for PvsNP.DiagonalWorkClock.accepted_diagonal_clock
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T13:09:08.925802+00:00
-- url     : https://prove2.me/submissions/399da5e4-c161-4a54-81aa-5bdcd3baae66

import Definitions.hex_ee.hex_58.Def_SingleTapeWorkBoundary

set_option autoImplicit false

open PvsNP.WorkBoundarySplice
set_option maxHeartbeats 1000000

namespace PvsNP.WorkBoundarySplice

variable {Q Γ : Type*}

theorem patch_step {M : Machine Q Γ} {cut : ℤ} {s : Bool} {a b : Config Q Γ}
    (active : rightOf cut a.head = s) (run : step M a = some b)
    (other : Config Q Γ) :
    step M (patch cut s a other) = some (patch cut s b other) := by
  cases a with
  | mk q h tape =>
    change rightOf cut h = s at active
    cases command : M q (tape h) with
    | none => simp only [step,command,Option.map_none,reduceCtorEq] at run
    | some v =>
      rcases v with ⟨q',symbol,move⟩
      simp only [step,command,Option.map_some,Option.some.injEq] at run
      subst b
      simp only [step,patch,active,if_true,command,Option.map_some,Option.some.injEq,
        Config.mk.injEq,true_and]
      funext i
      by_cases hi : i = h
      · subst i
        simp only [write,if_true,active]
      · by_cases side : rightOf cut i = s <;> simp [write,hi,side]

theorem step_preserves_other_cell {M : Machine Q Γ} {a b : Config Q Γ}
    (run : step M a = some b) {cell : ℤ} (remote : cell ≠ a.head) :
    b.tape cell = a.tape cell := by
  unfold step at run
  cases command : M a.state (a.tape a.head) with
  | none => simp only [command,Option.map_none,reduceCtorEq] at run
  | some v =>
    rcases v with ⟨q,c,d⟩
    simp only [command,Option.map_some,Option.some.injEq] at run
    subst b
    exact if_neg remote

theorem step_unit {M : Machine Q Γ} {a b : Config Q Γ}
    (run : step M a = some b) : a.head-1 ≤ b.head ∧ b.head ≤ a.head+1 := by
  unfold step at run
  cases command : M a.state (a.tape a.head) with
  | none => simp only [command,Option.map_none,reduceCtorEq] at run
  | some v =>
    rcases v with ⟨q,c,d⟩
    simp only [command,Option.map_some,Option.some.injEq] at run
    subst b
    change a.head-1 ≤ d.shift a.head ∧ d.shift a.head ≤ a.head+1
    cases d <;> simp only [Motion.shift] <;> omega

theorem step_arrival_head {M : Machine Q Γ} {a b : Config Q Γ}
    (run : step M a = some b) (cut : ℤ)
    (cross : rightOf cut b.head ≠ rightOf cut a.head) :
    b.head = if rightOf cut a.head then cut else cut+1 := by
  have distance := step_unit run
  by_cases start : cut < a.head
  · have hs : rightOf cut a.head = true := decide_eq_true start
    have finish : ¬ cut < b.head := by
      intro hx
      exact cross ((decide_eq_true hx).trans hs.symm)
    rw [hs]
    change b.head = cut
    omega
  · have hs : rightOf cut a.head = false := decide_eq_false start
    have finish : cut < b.head := by
      by_contra hx
      exact cross ((decide_eq_false hx).trans hs.symm)
    rw [hs]
    change b.head = cut+1
    omega

namespace Stays

theorem side {M : Machine Q Γ} {cut : ℤ} {a b : Config Q Γ} {n : ℕ}
    (segment : Stays M cut a b n) : rightOf cut b.head = rightOf cut a.head := by
  induction segment with
  | refl => rfl
  | next _ eq _ ih => exact ih.trans eq

theorem unchanged {M : Machine Q Γ} {cut : ℤ} {a b : Config Q Γ} {n : ℕ}
    (segment : Stays M cut a b n) {i : ℤ} (remote : rightOf cut i ≠ rightOf cut a.head) :
    b.tape i = a.tape i := by
  induction segment with
  | refl => rfl
  | next h eq _ ih =>
    exact (ih (fun atB => remote (atB.trans eq))).trans
      (step_preserves_other_cell h (fun same => remote (congrArg (rightOf cut) same)))

theorem patched {M : Machine Q Γ} {cut : ℤ} {a b other : Config Q Γ} {n : ℕ}
    (segment : Stays M cut a b n) :
    Stays M cut (patch cut (rightOf cut a.head) a other)
      (patch cut (rightOf cut a.head) b other) n := by
  induction segment with
  | refl => exact .refl _
  | @next a b c n h eq _ ih =>
    refine .next (patch_step rfl h other) eq ?_
    rw [eq] at ih
    exact ih

end Stays

namespace Exits

theorem side {M : Machine Q Γ} {cut : ℤ} {a b : Config Q Γ} {n : ℕ}
    (exit : Exits M cut a b n) : rightOf cut b.head ≠ rightOf cut a.head := by
  obtain ⟨p,m,_,segment,_,h⟩ := exit
  exact fun same => h (same.trans segment.side.symm)

theorem arrival {M : Machine Q Γ} {cut : ℤ} {a b : Config Q Γ} {n : ℕ}
    (exit : Exits M cut a b n) :
    b.head = if rightOf cut a.head then cut else cut+1 := by
  obtain ⟨p,m,_,segment,last,h⟩ := exit
  exact (step_arrival_head last cut h).trans (congrArg (fun s => if s then cut else cut+1) segment.side)

theorem unchanged {M : Machine Q Γ} {cut : ℤ} {a b : Config Q Γ} {n : ℕ}
    (exit : Exits M cut a b n) {i : ℤ} (remote : rightOf cut i ≠ rightOf cut a.head) :
    b.tape i = a.tape i := by
  obtain ⟨p,m,_,segment,last,_⟩ := exit
  exact (step_preserves_other_cell last
    (fun same => remote ((congrArg (rightOf cut) same).trans segment.side))).trans
    (segment.unchanged remote)

theorem patched {M : Machine Q Γ} {cut : ℤ} {a b other : Config Q Γ} {n : ℕ}
    (exit : Exits M cut a b n) :
    Exits M cut (patch cut (rightOf cut a.head) a other)
      (patch cut (rightOf cut a.head) b other) n := by
  obtain ⟨p,m,eq,segment,last,h⟩ := exit
  exact ⟨patch cut (rightOf cut a.head) p other,m,eq,segment.patched,
    patch_step segment.side last other,h⟩

end Exits

private theorem switch_after_exits {M : Machine Q Γ} {cut : ℤ}
    {a b a' b' : Config Q Γ} {n m : ℕ} (ha : Exits M cut a a' n)
    (hb : Exits M cut b b' m) (sameHead : a.head = b.head) (sameState : a'.state = b'.state) :
    patch cut (rightOf cut a.head) a' b = patch cut (rightOf cut b'.head) b' a' := by
  have side0 := congrArg (rightOf cut) sameHead
  have side1 : rightOf cut b'.head ≠ rightOf cut a.head := fun hs => hb.side (hs.trans side0)
  have sameArrival : a'.head = b'.head :=
    ha.arrival.trans ((congrArg (fun s => if s then cut else cut+1) side0).trans hb.arrival.symm)
  have tapeEq : (patch cut (rightOf cut a.head) a' b).tape =
      (patch cut (rightOf cut b'.head) b' a').tape := by
    funext i
    by_cases hi : rightOf cut i = rightOf cut a.head
    · simp [patch,hi,side1.symm]
    · have hs : rightOf cut i = rightOf cut b'.head := by
        cases h : rightOf cut i <;> cases ha : rightOf cut a.head <;> cases hb : rightOf cut b'.head <;>
          simp_all
      have tape := hb.unchanged (i := i) (fun h => hi (h.trans side0.symm))
      simpa only [patch,if_neg hi,if_pos hs] using tape.symm

  dsimp only [patch] at tapeEq ⊢
  rw [sameState,sameArrival,tapeEq]

/-- Equal accepting work-boundary records permit splicing opposite initial
half-tapes. The result preserves the record and uses at most the sum of the
two runs' step counts. -/
theorem splice {M : Machine Q Γ} {cut : ℤ} {accept : Q → Prop}
    {record : List Q} {a b : Config Q Γ} {n m : ℕ}
    (sameHead : a.head = b.head)
    (left : Run M cut accept a record n) (right : Run M cut accept b record m) :
    ∃ k, k ≤ n+m ∧ Run M cut accept (patch cut (rightOf cut a.head) a b) record k := by
  induction record generalizing a b n m with
  | nil =>
    cases left with
    | finish stay accepts =>
      exact ⟨n,Nat.le_add_right _ _,.finish stay.patched accepts⟩
  | cons q record ih =>
    cases left with
    | @cross _ a' n₁ n₂ _ _ leftState leftExit leftRest =>
      cases right with
      | @cross _ b' m₁ m₂ _ _ rightState rightExit rightRest =>
        have obs : a'.state = b'.state := leftState.trans rightState.symm
        have arrival : b'.head = a'.head :=
          rightExit.arrival.trans (by rw [← sameHead,leftExit.arrival])
        obtain ⟨k,hk,rec⟩ := ih arrival rightRest leftRest
        have exchange := switch_after_exits leftExit rightExit sameHead obs
        have mixedExit := leftExit.patched (other := b)
        have mixedState : (patch cut (rightOf cut a.head) a' b).state = q := leftState
        refine ⟨n₁+k,by omega,.cross mixedState mixedExit ?_⟩
        rw [exchange]
        exact rec

end PvsNP.WorkBoundarySplice


namespace PvsNP.DiagonalFiberBudget

open scoped BigOperators

variable {A Tag Code : Type} [Fintype A] [Fintype Tag] [Fintype Code]

/-- The number of ordered pairs sharing a tag is at least the square
of the population divided by the number of tags. -/
theorem square_population_le_tags_mul_codes (tag : A → Tag)
    (encode : {p : A × A // tag p.1 = tag p.2} → Code)
    (unique : Function.Injective encode) :
    Fintype.card A ^ 2 ≤ Fintype.card Tag * Fintype.card Code := by
  classical
  let Fiber (t : Tag) := {a : A // tag a = t}
  let matching : (Σ t, Fiber t × Fiber t) ≃ {p : A × A // tag p.1 = tag p.2} :=
    { toFun := fun ⟨_,a,b⟩ => ⟨(a.val,b.val),a.prop.trans b.prop.symm⟩
      invFun := fun ⟨⟨a,b⟩,eq⟩ => ⟨tag a,⟨a,rfl⟩,⟨b,eq.symm⟩⟩
      left_inv := by
        rintro ⟨t,⟨a,ha⟩,⟨b,hb⟩⟩
        subst t
        rfl
      right_inv := by
        rintro ⟨⟨a,b⟩,eq⟩
        rfl }
  let partition : A ≃ (Σ t, Fiber t) :=
    { toFun := fun a => ⟨tag a,a,rfl⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨t,a,ha⟩
        subst t
        rfl }
  have fibers : (∑ t : Tag, Fintype.card (Fiber t)) = Fintype.card A := by
    rw [Fintype.card_congr partition,Fintype.card_sigma]
  have count : (∑ t : Tag, (Fintype.card (Fiber t))^2) ≤ Fintype.card Code := by
    have bound := Fintype.card_le_of_injective (encode ∘ matching) (unique.comp matching.injective)
    simpa only [Fintype.card_sigma,Fintype.card_prod,pow_two] using bound
  have square : Fintype.card A ^ 2 ≤ Fintype.card Tag * ∑ t : Tag, (Fintype.card (Fiber t))^2 := by
    simpa [fibers] using
      (Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Tag))
        (fun _ => (1 : ℕ)) (fun t => Fintype.card (Fiber t)))
  exact square.trans (Nat.mul_le_mul_left _ count)

end PvsNP.DiagonalFiberBudget


namespace PvsNP.WorkCutCounting

open scoped BigOperators

/-- The ordered control labels carried by transitions across the given edge. -/
def record {E Q : Type} [DecidableEq E] (edge : E) (events : List (E × Q)) : List Q :=
  events.filterMap (fun event => if event.1 = edge then some event.2 else none)

/-- Each recorded machine transition crosses exactly one edge. -/
theorem total_record_length {E Q : Type} [Fintype E] [DecidableEq E] (events : List (E × Q)) :
    ∑ edge : E, (record edge events).length = events.length := by
  induction events with
  | nil => simp [record]
  | cons e events ih =>
    have step (edge : E) : (record edge (e :: events)).length =
        (record edge events).length + if e.1 = edge then 1 else 0 := by
      by_cases hit : e.1 = edge <;> simp [record,hit]
    simp [step,Finset.sum_add_distrib,ih,Finset.sum_ite_eq]

end PvsNP.WorkCutCounting

namespace PvsNP.DiagonalWorkClockAux

open PvsNP.DiagonalFiberBudget PvsNP.WorkBoundarySplice PvsNP.WorkCutCounting

variable {A Q Γ E Code Word : Type}

private theorem short_pair_bound [Fintype A] [Fintype Q] [Fintype Code]
    (trace : A → List Q) (r : ℕ)
    (encode : {p : A × A // trace p.1 = trace p.2} → Code)
    (unique : Function.Injective encode) :
    (Finset.univ.filter fun a => (trace a).length < r).card ^ 2 ≤
      (Fintype.card Q+1)^r * Fintype.card Code := by
  classical
  let shorter := Finset.univ.filter fun a => (trace a).length < r
  let tag : shorter → Fin r → Option Q := fun a i => (trace a.val)[i.val]?
  have faithful {a b : shorter} (same : tag a = tag b) : trace a.val = trace b.val := by
    apply List.ext_getElem?
    intro i
    by_cases small : i < r
    · exact congrFun same ⟨i,small⟩
    · have sa : (trace a.val).length < r := (Finset.mem_filter.mp a.prop).2
      have sb : (trace b.val).length < r := (Finset.mem_filter.mp b.prop).2
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  let lift : {p : shorter × shorter // tag p.1 = tag p.2} →
      {p : A × A // trace p.1 = trace p.2} :=
    fun p => ⟨(p.val.1.val,p.val.2.val),faithful p.prop⟩
  have liftInj : Function.Injective lift := by
    intro u v same
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun p => p.val.1) same))
      (Subtype.ext (congrArg (fun p => p.val.2) same))
  have bound := square_population_le_tags_mul_codes tag (encode ∘ lift) (unique.comp liftInj)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using bound

private theorem edge_average [Fintype A] [Fintype Q] [Fintype Code]
    (trace : A → List Q) (r : ℕ)
    (encode : {p : A × A // trace p.1 = trace p.2} → Code)
    (unique : Function.Injective encode)
    (capacity : 4*((Fintype.card Q+1)^r * Fintype.card Code) ≤ Fintype.card A^2) :
    Fintype.card A*r ≤ 2*∑ a, (trace a).length := by
  classical
  let short := Finset.univ.filter fun a => (trace a).length < r
  let long := Finset.univ.filter fun a => r ≤ (trace a).length
  have split : short.card + long.card = Fintype.card A := by
    simpa only [short,long,not_lt,Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset A)) (p := fun a => (trace a).length < r))
  have square : (2*short.card)^2 ≤ Fintype.card A^2 := by
    calc
      _ = 4*short.card^2 := by ring
      _ ≤ 4*((Fintype.card Q+1)^r * Fintype.card Code) :=
        Nat.mul_le_mul_left 4 (short_pair_bound trace r encode unique)
      _ ≤ _ := capacity
  have shortHalf : 2*short.card ≤ Fintype.card A :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp square
  have longHalf : Fintype.card A ≤ 2*long.card := by omega
  calc
    _ ≤ (2*long.card)*r := Nat.mul_le_mul_right r longHalf
    _ = 2*∑ _a ∈ long, r := by
      have eval : (∑ _a ∈ long, r) = long.card*r := by simp [Nat.mul_comm]
      rw [eval]
      ring
    _ ≤ 2*∑ a ∈ long, (trace a).length :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2))
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- At each selected edge, equal crossing records make an accepted mixed
pair. The same finite code space may contain many accepted off-diagonals.
Counting pairs in each record fiber gives a lower bound on the total
number of head crossings without requiring unique diagonal records. -/
theorem accepted_diagonal_clock [Fintype A] [Nonempty A] [Fintype Q] [Fintype Code]
    [Fintype E] [DecidableEq E]
    (M : Machine Q Γ) (wanted : Q → Prop) (cut : E → ℤ)
    (start : A → A → Config Q Γ) (position : ℤ)
    (sameHead : ∀ a b, (start a b).head = position)
    (mixed : ∀ e a b, patch (cut e) (rightOf (cut e) position) (start a a) (start b b) = start a b)
    (events : A → List (E × Q)) (time : A → ℕ)
    (run : ∀ a e, Run M (cut e) wanted (start a a) (record e (events a)) (time a))
    (bounded : ∀ a, (events a).length ≤ time a)
    (word : A × A → Word) (unique : Function.Injective word) (decode : Code → Word)
    (sound : ∀ e a b rs ticks, Run M (cut e) wanted (start a b) rs ticks →
      ∃ c, decode c = word (a,b))
    (r : ℕ) (capacity : 4*((Fintype.card Q+1)^r * Fintype.card Code) ≤ Fintype.card A^2) :
    ∃ a, Fintype.card E*r ≤ 2*time a := by
  classical
  have accepts (e : E) (p : {p : A × A //
      record e (events p.1) = record e (events p.2)}) :
      ∃ c, decode c = word p.val := by
    have first := run p.val.1 e
    have second := run p.val.2 e
    rw [p.prop] at first
    obtain ⟨ticks,_,spliced⟩ := splice
      ((sameHead p.val.1 p.val.1).trans (sameHead p.val.2 p.val.2).symm) first second
    rw [sameHead,mixed] at spliced
    exact sound e _ _ _ ticks spliced
  have each (e : E) : Fintype.card A*r ≤ 2*∑ a, (record e (events a)).length := by
    apply edge_average (fun a => record e (events a)) r (fun p => (accepts e p).choose) _ capacity
    intro p q same
    apply Subtype.ext
    apply unique
    change (accepts e p).choose = (accepts e q).choose at same
    exact (accepts e p).choose_spec.symm.trans
      ((congrArg decode same).trans (accepts e q).choose_spec)
  have sum : Fintype.card A*(Fintype.card E*r) ≤ 2*∑ a, (events a).length := by
    calc
      _ = ∑ _e : E, Fintype.card A*r := by simp [Nat.mul_left_comm]
      _ ≤ ∑ e : E, 2*∑ a, (record e (events a)).length :=
        Finset.sum_le_sum (fun e _ => each e)
      _ = 2*∑ a : A, ∑ e, (record e (events a)).length := by
        rw [← Finset.mul_sum,Finset.sum_comm]
      _ = _ := by simp [total_record_length]
  obtain ⟨a,_,highest⟩ := Finset.exists_max_image (Finset.univ : Finset A) time Finset.univ_nonempty
  have total : (∑ b, (events b).length) ≤ Fintype.card A*time a := by
    calc
      _ ≤ ∑ _b : A, time a := Finset.sum_le_sum (fun b h => (bounded b).trans (highest b h))
      _ = _ := by simp
  refine ⟨a,Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := A))⟩
  exact sum.trans ((Nat.mul_le_mul_left _ total).trans_eq (by ring))

end PvsNP.DiagonalWorkClockAux

theorem solution {A Q Γ E Code Word : Type}
    [Fintype A] [Nonempty A] [Fintype Q] [Fintype Code]
    [Fintype E] [DecidableEq E]
    (M : Machine Q Γ) (wanted : Q → Prop) (cut : E → ℤ)
    (start : A → A → Config Q Γ) (position : ℤ)
    (sameHead : ∀ a b, (start a b).head = position)
    (mixed : ∀ e a b, patch (cut e) (rightOf (cut e) position) (start a a) (start b b) = start a b)
    (events : A → List (E × Q)) (time : A → ℕ)
    (run : ∀ a e, Run M (cut e) wanted (start a a) ((events a).filterMap (fun event => if event.1 = e then some event.2 else none)) (time a))
    (bounded : ∀ a, (events a).length ≤ time a)
    (word : A × A → Word) (unique : Function.Injective word) (decode : Code → Word)
    (sound : ∀ e a b rs ticks, Run M (cut e) wanted (start a b) rs ticks →
      ∃ c, decode c = word (a,b))
    (r : ℕ) (capacity : 4*((Fintype.card Q+1)^r * Fintype.card Code) ≤ Fintype.card A^2) :
    ∃ a, Fintype.card E*r ≤ 2*time a := by
  exact PvsNP.DiagonalWorkClockAux.accepted_diagonal_clock M wanted cut start position sameHead
    mixed events time run bounded word unique decode sound r capacity
