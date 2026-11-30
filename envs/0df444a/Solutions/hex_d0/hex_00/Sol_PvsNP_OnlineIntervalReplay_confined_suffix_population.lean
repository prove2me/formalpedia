-- Prove2me | solution 1 for PvsNP.OnlineIntervalReplay.confined_suffix_population
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T13:34:16.339581+00:00
-- url     : https://prove2.me/submissions/1edaa6a0-44e9-4330-abf9-88f02694edfe

import Definitions.hex_ee.hex_05.Def_JointInputBlockRun

set_option autoImplicit false

open PvsNP.WorkBoundarySplice PvsNP.OnlineWindowIO PvsNP.OnlineJointHybrid

namespace PvsNP.OnlineWindowIO

theorem OnlineRun.append {S A : Type} {M : OnlineMachine S A} {a b c : OnlineConfig S A}
    {n m : ℕ} (first : OnlineRun M a b n) (rest : OnlineRun M b c m) :
    OnlineRun M a c (n+m) := by
  induction first with
  | refl => simpa using rest
  | next h _ ih => simpa [Nat.add_right_comm] using OnlineRun.next h (ih rest)

end PvsNP.OnlineWindowIO

namespace PvsNP.OnlineJointHybrid

open WorkBoundarySplice OnlineWindowIO

variable {Q A : Type}

theorem BlockRun.append_suffix {M : OnlineMachine Q A} {a b : Config Q A}
    {block : List Bool} {ticks : ℕ} (run : BlockRun M a block b ticks) (suffix : List Bool) :
    OnlineRun M (a,block++suffix) (b,suffix) ticks := by
  induction run with
  | empty c => exact .refl _
  | @next a c bit rest q symbol move eat ticks cmd tail ih =>
    apply OnlineRun.next ?_ ih
    cases eat <;> simp [onlineStep,cmd,unreadAfter]

/-- Ordered concatenation of the finitely many input blocks. -/
def assemble : {n : ℕ} → (Fin n → List Bool) → List Bool
  | 0, _ => []
  | _+1, words => words 0 ++ assemble (fun j => words j.succ)

end PvsNP.OnlineJointHybrid

namespace PvsNP.OnlineIntervalReplayAux

open PvsNP.WorkBoundarySplice PvsNP.OnlineWindowIO

variable {Q Γ : Type}

def Inside (lo hi p : ℤ) : Prop := lo ≤ p ∧ p ≤ hi

/-- Every clocked configuration, including the endpoint, keeps the head
in the indicated physical work-tape interval. -/
inductive IntervalRun (M : OnlineMachine Q Γ) (lo hi : ℤ) :
    OnlineConfig Q Γ → OnlineConfig Q Γ → ℕ → Prop
  | refl (c : OnlineConfig Q Γ) : Inside lo hi c.1.head → IntervalRun M lo hi c c 0
  | next {a b c : OnlineConfig Q Γ} {t : ℕ} :
      Inside lo hi a.1.head → onlineStep M a = some b →
      IntervalRun M lo hi b c t → IntervalRun M lo hi a c (t+1)

theorem IntervalRun.start_inside {M : OnlineMachine Q Γ} {lo hi : ℤ}
    {a z : OnlineConfig Q Γ} {t : ℕ} (run : IntervalRun M lo hi a z t) :
    Inside lo hi a.1.head := by
  cases run with
  | refl _ h => exact h
  | next h _ _ => exact h

theorem IntervalRun.finish_inside {M : OnlineMachine Q Γ} {lo hi : ℤ}
    {a z : OnlineConfig Q Γ} {t : ℕ} (run : IntervalRun M lo hi a z t) :
    Inside lo hi z.1.head := by
  induction run with
  | refl _ h => exact h
  | next _ _ _ ih => exact ih

theorem IntervalRun.toOnlineRun {M : OnlineMachine Q Γ} {lo hi : ℤ}
    {a z : OnlineConfig Q Γ} {t : ℕ} (run : IntervalRun M lo hi a z t) :
    OnlineRun M a z t := by
  induction run with
  | refl c _ => exact .refl c
  | next _ step _ ih => exact .next step ih

structure Aligned (lo hi delta : ℤ) (a b : OnlineConfig Q Γ) : Prop where
  control : a.1.state = b.1.state
  head : b.1.head = a.1.head+delta
  tape : ∀ p, Inside lo hi p → a.1.tape p = b.1.tape (p+delta)
  suffix : a.2 = b.2

private theorem shift_add (direction : Motion) (p delta : ℤ) :
    direction.shift (p+delta) = direction.shift p + delta := by
  cases direction <;> simp [Motion.shift] <;> omega

private theorem Aligned.step {M : OnlineMachine Q Γ} {lo hi delta : ℤ}
    {a b a' : OnlineConfig Q Γ} (same : Aligned lo hi delta a b)
    (here : Inside lo hi a.1.head) (transition : onlineStep M a = some a') :
    ∃ b', onlineStep M b = some b' ∧ Aligned lo hi delta a' b' := by
  have observed : a.1.tape a.1.head = b.1.tape b.1.head := by
    rw [same.head]
    exact same.tape _ here
  unfold onlineStep at transition
  cases cmd : M a.1.state (a.1.tape a.1.head) a.2.head? with
  | none => simp [cmd] at transition
  | some result =>
    rcases result with ⟨next,symbol,direction,eat⟩
    rw [cmd,Option.map_some,Option.some.injEq] at transition
    subst a'
    let after : OnlineConfig Q Γ :=
      (⟨next,direction.shift b.1.head,write b.1.tape b.1.head symbol⟩,unreadAfter eat b.2)
    refine ⟨after,?_,⟨rfl,?_,?_,?_⟩⟩
    · unfold onlineStep
      rw [← same.control,← observed,← same.suffix,cmd]
      simp [after,same.suffix]
    · change direction.shift b.1.head = direction.shift a.1.head+delta
      rw [same.head,shift_add]
    · intro p within
      change write a.1.tape a.1.head symbol p =
        write b.1.tape b.1.head symbol (p+delta)
      rw [same.head]
      by_cases eq : p = a.1.head
      · simp [write,eq]
      · have neq : p+delta ≠ a.1.head+delta := by omega
        simp [write,eq,neq,same.tape p within]
    · exact congrArg (unreadAfter eat) same.suffix

theorem Aligned.same_halt {M : OnlineMachine Q Γ} {lo hi delta : ℤ}
    {a b : OnlineConfig Q Γ} (same : Aligned lo hi delta a b)
    (here : Inside lo hi a.1.head) (halt : onlineStep M a = none) :
    onlineStep M b = none := by
  have observed : a.1.tape a.1.head = b.1.tape b.1.head := by
    rw [same.head]
    exact same.tape _ here
  unfold onlineStep at halt ⊢
  rw [← same.control,← observed,← same.suffix,Option.map_eq_none_iff]
  exact Option.map_eq_none_iff.mp halt

/-- A continuation can be replayed on a different work tape and absolute
head position. Only symbols in its actual enclosing interval are used. -/
theorem IntervalRun.replay {M : OnlineMachine Q Γ} {lo hi delta : ℤ}
    {a last : OnlineConfig Q Γ} {ticks : ℕ} (run : IntervalRun M lo hi a last ticks)
    {b : OnlineConfig Q Γ} (same : Aligned lo hi delta a b) :
    ∃ out, IntervalRun M (lo+delta) (hi+delta) b out ticks ∧ Aligned lo hi delta last out := by
  induction run generalizing b with
  | refl a inside =>
    refine ⟨b,.refl _ ?_,same⟩
    unfold Inside at inside ⊢
    rw [same.head]
    omega
  | @next a a' last ticks inside one tail ih =>
    obtain ⟨b',step,agrees⟩ := same.step inside one
    obtain ⟨out,walk,ends⟩ := ih agrees
    refine ⟨out,.next ?_ step walk,ends⟩
    unfold Inside at inside ⊢
    rw [same.head]
    omega

theorem IntervalRun.replay_halt {M : OnlineMachine Q Γ} {lo hi delta : ℤ}
    {a last : OnlineConfig Q Γ} {ticks : ℕ} (run : IntervalRun M lo hi a last ticks)
    {b : OnlineConfig Q Γ} (same : Aligned lo hi delta a b) (halt : onlineStep M last = none) :
    ∃ out, OnlineRun M b out ticks ∧ onlineStep M out = none ∧ out.1.state = last.1.state := by
  obtain ⟨out,walk,ends⟩ := run.replay same
  exact ⟨out,walk.toOnlineRun,ends.same_halt run.finish_inside halt,ends.control.symm⟩

end PvsNP.OnlineIntervalReplayAux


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


namespace PvsNP.OnlineIntervalReplayAux

open PvsNP.WorkBoundarySplice PvsNP.OnlineWindowIO PvsNP.OnlineJointHybrid
open PvsNP.DiagonalFiberBudget

variable {A Q Γ Code : Type}

abbrev IntervalTag (Q Γ : Type) (r : ℕ) :=
  Q × Fin (r+1) × (Fin (r+1) → Γ)

def intervalTag (r : ℕ) (a : Config Q Γ) (lo : ℤ)
    (fits : Inside lo (lo+(r:ℤ)) a.head) : IntervalTag Q Γ r :=
  (a.state,⟨(a.head-lo).toNat,by unfold Inside at fits; omega⟩,
    fun i => a.tape (lo+(i.val:ℤ)))

theorem intervalTag_aligned {r : ℕ} {a b : Config Q Γ} {lo lo' : ℤ}
    (fits : Inside lo (lo+(r:ℤ)) a.head) (fits' : Inside lo' (lo'+(r:ℤ)) b.head)
    (same : intervalTag r a lo fits = intervalTag r b lo' fits') (bits : List Bool) :
    Aligned lo (lo+(r:ℤ)) (lo'-lo) (a,bits) (b,bits) := by
  refine ⟨congrArg Prod.fst same,?_,?_,rfl⟩
  · have offsets := congrArg (fun c : IntervalTag Q Γ r => c.2.1.val) same
    change (a.head-lo).toNat = (b.head-lo').toNat at offsets
    unfold Inside at fits fits'
    change b.head = a.head+(lo'-lo)
    omega
  · intro p inside
    let i : Fin (r+1) := ⟨(p-lo).toNat,by unfold Inside at inside; omega⟩
    have pos : lo+(i.val:ℤ) = p := by
      have below := inside.1
      dsimp [i]
      omega
    have pos' : lo'+(i.val:ℤ) = p+(lo'-lo) := by omega
    have agrees := congrArg (fun c : IntervalTag Q Γ r => c.2.2 i) same
    change a.tape (lo+(i.val:ℤ)) = b.tape (lo'+(i.val:ℤ)) at agrees
    rwa [pos,pos'] at agrees

theorem intervalTag_card [Fintype Q] [Fintype Γ] (r : ℕ) :
    Fintype.card (IntervalTag Q Γ r) = Fintype.card Q*(r+1)*(Fintype.card Γ)^(r+1) := by
  simp [Nat.mul_assoc]

/-- At a common input cut, short accepting continuations can be grouped
by finite local windows with arbitrary absolute head positions. All
ordered pairs in a window class must yield accepted mixed inputs. -/
theorem confined_population [Fintype A] [Fintype Q] [Fintype Γ] [Fintype Code]
    (M : OnlineMachine Q Γ) (start : Config Q Γ) (wanted : Q → Prop)
    (front back : A → List Bool) (r : ℕ)
    (middle : A → Config Q Γ) (last : A → OnlineConfig Q Γ)
    (preTicks postTicks : A → ℕ) (left : A → ℤ)
    (frontRun : ∀ a, BlockRun M start (front a) (middle a) (preTicks a))
    (suffix : ∀ a, IntervalRun M (left a) (left a+(r:ℤ))
      (middle a,back a) (last a) (postTicks a))
    (halt : ∀ a, onlineStep M (last a) = none) (accept : ∀ a, wanted (last a).1.state)
    (decode : Code → List Bool)
    (distinct : Function.Injective (fun ab : A × A => front ab.1 ++ back ab.2))
    (sound : ∀ a b z ticks,
      OnlineRun M (start,front a ++ back b) z ticks → onlineStep M z = none →
      wanted z.1.state → ∃ c, decode c = front a ++ back b) :
    Fintype.card A^2 ≤
      (Fintype.card Q*(r+1)*(Fintype.card Γ)^(r+1))*Fintype.card Code := by
  let tag (a : A) : IntervalTag Q Γ r := intervalTag r (middle a) (left a) (suffix a).start_inside
  have mix (p : {ab : A × A // tag ab.1 = tag ab.2}) :
      ∃ c, decode c = front p.val.1 ++ back p.val.2 := by
    have aligned := intervalTag_aligned (suffix p.val.2).start_inside (suffix p.val.1).start_inside
      p.prop.symm (back p.val.2)
    obtain ⟨z,tail,stop,same⟩ := (suffix p.val.2).replay_halt aligned (halt p.val.2)
    have path := ((frontRun p.val.1).append_suffix (back p.val.2)).append tail
    exact sound p.val.1 p.val.2 z _ path stop (same.symm ▸ accept p.val.2)
  let code (p : {ab : A × A // tag ab.1 = tag ab.2}) : Code := (mix p).choose
  have inj : Function.Injective code := by
    intro x y eq
    apply Subtype.ext
    apply distinct
    exact (mix x).choose_spec.symm.trans ((congrArg decode eq).trans (mix y).choose_spec)
  simpa only [intervalTag_card] using square_population_le_tags_mul_codes tag code inj

end PvsNP.OnlineIntervalReplayAux

open PvsNP.OnlineIntervalReplayAux

private theorem interval_trace {Q Γ : Type} {M : OnlineMachine Q Γ} {lo hi : ℤ} {n : ℕ}
    (path : Fin (n+1) → OnlineConfig Q Γ)
    (step : ∀ i : Fin n, onlineStep M (path i.castSucc) = some (path i.succ))
    (inside : ∀ i, Inside lo hi (path i).1.head) :
    IntervalRun M lo hi (path 0) (path (Fin.last n)) n := by
  induction n with
  | zero => exact .refl _ (inside 0)
  | succ n ih =>
    have tail := ih (fun i => path i.succ) (fun i => step i.succ) (fun i => inside i.succ)
    exact .next (inside 0) (step 0) tail

theorem solution {A Q Γ Code : Type}
    [Fintype A] [Fintype Q] [Fintype Γ] [Fintype Code]
    (M : OnlineMachine Q Γ) (start : Config Q Γ) (wanted : Q → Prop)
    (front back : A → List Bool) (r : ℕ)
    (middle : A → Config Q Γ) (last : A → OnlineConfig Q Γ)
    (preTicks postTicks : A → ℕ) (left : A → ℤ)
    (frontRun : ∀ a, BlockRun M start (front a) (middle a) (preTicks a))
    (suffix : ∀ a, ∃ path : Fin (postTicks a+1) → OnlineConfig Q Γ,
      path 0 = (middle a,back a) ∧ path (Fin.last (postTicks a)) = last a ∧
      (∀ i : Fin (postTicks a), onlineStep M (path i.castSucc) = some (path i.succ)) ∧
      (∀ i, left a ≤ (path i).1.head ∧ (path i).1.head ≤ left a+(r:ℤ)))
    (halt : ∀ a, onlineStep M (last a) = none) (accept : ∀ a, wanted (last a).1.state)
    (decode : Code → List Bool)
    (distinct : Function.Injective (fun ab : A × A => front ab.1 ++ back ab.2))
    (sound : ∀ a b z ticks,
      OnlineRun M (start,front a ++ back b) z ticks → onlineStep M z = none →
      wanted z.1.state → ∃ c, decode c = front a ++ back b) :
    Fintype.card A^2 ≤
      (Fintype.card Q*(r+1)*(Fintype.card Γ)^(r+1))*Fintype.card Code := by
  apply PvsNP.OnlineIntervalReplayAux.confined_population M start wanted front back r middle last
    preTicks postTicks left frontRun ?_ halt accept decode distinct sound
  intro a
  obtain ⟨path,begins,ends,steps,within⟩ := suffix a
  have trace := interval_trace path steps within
  rwa [begins,ends] at trace
