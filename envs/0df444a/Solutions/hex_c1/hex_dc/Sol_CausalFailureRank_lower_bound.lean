-- Prove2me | solution 1 for CausalFailureRank.lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T15:40:18.676289+00:00
-- url     : https://prove2.me/submissions/47b1986a-b423-46d3-a7ed-0edb4055a748

import Definitions.hex_8c.hex_15.Def_CausalFailureRank_G
import Definitions.hex_b8.hex_c0.Def_CausalFailureRank_step
import Definitions.hex_df.hex_bf.Def_CausalFailureRank_V
import Mathlib.MeasureTheory.Constructions.Pi

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

theorem native_step_stage_mono (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) :
    st.stage ≤ (step I κ caps ω st a).stage := by
  unfold step
  split
  · exact le_rfl
  · cases a <;> simp only [State.atStage] <;> repeat' first | split |
      aesop (add simp [State.halt,State.advance])

theorem native_step_tape_local (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω ω' : Sample I) (st : State I) (a : Action N q)
    (he : ∀ i : Fin N, i.val = st.stage → ω i = ω' i) :
    step I κ caps ω st a = step I κ caps ω' st a := by
  have hh (h : st.stage < N) : ω ⟨st.stage,h⟩ = ω' ⟨st.stage,h⟩ := he _ rfl
  unfold step
  cases a <;> simp [State.atStage,hh]

theorem native_run_stage_mono (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    st.stage ≤ (runFrom I κ caps π st ω k).stage := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (native_step_stage_mono I κ caps ω _ _)

theorem native_run_tape_suffix (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω ω' : Sample I) (k : ℕ)
    (he : ∀ i : Fin N, st.stage ≤ i.val → ω i = ω' i) :
    runFrom I κ caps π st ω k = runFrom I κ caps π st ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom, ← ih]
    apply native_step_tape_local
    intro i hi
    apply he i
    exact (native_run_stage_mono I κ caps π st ω k).trans_eq hi.symm

noncomputable def nativePenalty (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (lam : ℝ) (ω : Sample I) : ℝ≥0∞ :=
    obsBillFrom I κ caps π st ω + ENNReal.ofReal lam * (if SuccessFrom I κ caps π st ω then 0 else 1)

theorem native_penalty_suffix (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (lam : ℝ) (ω ω' : Sample I)
    (he : ∀ i : Fin N, st.stage ≤ i.val → ω i = ω' i) :
    nativePenalty I κ caps π st lam ω = nativePenalty I κ caps π st lam ω' := by
  have H (k) := native_run_tape_suffix I κ caps π st ω ω' k he
  have E : SuccessFrom I κ caps π st ω ↔ SuccessFrom I κ caps π st ω' := by
    simp only [SuccessFrom,H]
  by_cases hs : SuccessFrom I κ caps π st ω'
  · simp only [nativePenalty,if_pos hs,if_pos (E.mpr hs),obsBillFrom,H]
  · simp only [nativePenalty,if_neg hs,if_neg (fun h => hs (E.mp h)),obsBillFrom,H]

end NativeLowerPK
end CausalFailureRank

end

section
open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

theorem event_obs_le_charge {I : Instance N q} (e : Event I) : e.obsCharge ≤ e.charge := by
  cases e <;> simp [Event.charge,Event.obsCharge,I.f_nonneg]

theorem step_history_append (I : Instance N q) (κ : Contract) (caps : Caps N) (ω : Sample I)
    (st : State I) (a : Action N q) : ∃ es, (step I κ caps ω st a).history = st.history ++ es := by
  unfold step
  split
  · exact ⟨[],by simp⟩
  · cases a <;> simp only [State.atStage] <;> repeat' first | split | aesop (add simp [State.halt,State.advance,List.append_assoc])

theorem run_history_append (I : Instance N q) (κ : Contract) (caps : Caps N) (ω : Sample I)
    (st : State I) (π : History I → Action N q) (n : ℕ) :
    ∃ es, (runFrom I κ caps π st ω n).history = st.history ++ es := by
  induction n with
  | zero => exact ⟨[],by simp [runFrom]⟩
  | succ n ih =>
    obtain ⟨es,he⟩ := ih
    obtain ⟨es',he'⟩ := step_history_append I κ caps ω (runFrom I κ caps π st ω n)
      (π (runFrom I κ caps π st ω n).history)
    refine ⟨es++es',?_⟩
    rw [runFrom,he',he,List.append_assoc]

theorem obsBillFrom_le_billFrom (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) :
    obsBillFrom I κ caps π st ω ≤ billFrom I κ caps π st ω := by
  unfold obsBillFrom billFrom
  apply iSup_mono
  intro n
  obtain ⟨es,he⟩ := run_history_append I κ caps ω st π n
  rw [he,List.map_append,List.map_append,List.sum_append,List.sum_append,add_sub_cancel_left,add_sub_cancel_left]
  apply ENNReal.ofReal_le_ofReal
  clear he
  induction es with
  | nil => simp
  | cons e es ih => exact add_le_add (event_obs_le_charge e) ih

end NativeLowerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

theorem native_run_add (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k l : ℕ) :
    runFrom I κ caps π st ω (k+l) =
      runFrom I κ caps π (runFrom I κ caps π st ω k) ω l := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg (fun t : State I => step I κ caps ω t (π t.history)) ih

theorem native_step_terminal (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (hterm : st.stage = N)
    (hgood : st.wrong = ∅) :
    (step I κ caps ω st a).stage = N ∧ (step I κ caps ω st a).wrong = ∅ := by
  unfold step
  split
  · exact ⟨hterm,hgood⟩
  · cases a <;> simp [State.atStage,hterm,State.halt,hgood]
    split
    · split <;> simp [hterm,hgood,State.halt]
    · simp [hterm,hgood,State.halt]

theorem native_run_terminal (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (l : ℕ)
    (hterm : st.stage = N) (hgood : st.wrong = ∅) :
    (runFrom I κ caps π st ω l).stage = N ∧ (runFrom I κ caps π st ω l).wrong = ∅ := by
  induction l with
  | zero => exact ⟨hterm,hgood⟩
  | succ l ih => exact native_step_terminal I κ caps ω _ _ ih.1 ih.2

theorem native_success_at_cut (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    SuccessFrom I κ caps π st ω ↔
      SuccessFrom I κ caps π (runFrom I κ caps π st ω k) ω := by
  constructor
  · rintro ⟨n,hstage,hwrong⟩
    by_cases h : k ≤ n
    · refine ⟨n-k,?_⟩
      rw [← native_run_add, Nat.add_sub_of_le h]
      exact ⟨hstage,hwrong⟩
    · refine ⟨0,?_⟩
      simp only [runFrom]
      rw [show k = n + (k-n) by omega, native_run_add]
      exact native_run_terminal I κ caps π _ ω (k-n) hstage hwrong
  · rintro ⟨l,hstage,hwrong⟩
    refine ⟨k+l,?_⟩
    rw [native_run_add]
    exact ⟨hstage,hwrong⟩

noncomputable def pastObs {I : Instance N q} (st : State I) : ℝ :=
  (st.history.map Event.obsCharge).sum

theorem pastObs_le_run (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    pastObs st ≤ pastObs (runFrom I κ caps π st ω k) := by
  obtain ⟨es,he⟩ := run_history_append I κ caps ω st π k
  unfold pastObs
  rw [he,List.map_append,List.sum_append]
  apply le_add_of_nonneg_right
  clear he
  induction es with
  | nil => simp
  | cons a es ih =>
    apply add_nonneg _ ih
    cases a <;> simp [Event.obsCharge,(I.c_pos _).le]

theorem native_penalty_at_cut (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) (lam : ℝ) :
    ENNReal.ofReal (pastObs (runFrom I κ caps π st ω k) - pastObs st) +
      nativePenalty I κ caps π (runFrom I κ caps π st ω k) lam ω ≤
      nativePenalty I κ caps π st lam ω := by
  let t := runFrom I κ caps π st ω k
  have H := native_success_at_cut I κ caps π st ω k
  have hs : ENNReal.ofReal (pastObs t - pastObs st) + obsBillFrom I κ caps π t ω ≤
      obsBillFrom I κ caps π st ω := by
    unfold obsBillFrom
    rw [ENNReal.add_iSup]
    apply iSup_le
    intro l
    change ENNReal.ofReal (pastObs t - pastObs st) +
      ENNReal.ofReal (pastObs (runFrom I κ caps π t ω l) - pastObs t) ≤ _
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (pastObs_le_run I κ caps π st ω k))
      (sub_nonneg.mpr (pastObs_le_run I κ caps π t ω l))]
    rw [show pastObs t - pastObs st +
      (pastObs (runFrom I κ caps π t ω l) - pastObs t) =
       pastObs (runFrom I κ caps π t ω l) - pastObs st by ring]
    rw [← native_run_add]
    exact le_iSup (fun n => ENNReal.ofReal (pastObs (runFrom I κ caps π st ω n) - pastObs st)) (k+l)
  unfold nativePenalty
  by_cases h : SuccessFrom I κ caps π st ω
  · simp only [if_pos h,if_pos (H.mp h),mul_zero,add_zero]
    exact hs
  · simp only [if_neg h,if_neg (fun e => h (H.mpr e)),mul_one,← add_assoc]
    exact add_le_add hs (le_refl _)

end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

def frozenRun (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I) : ℕ → State I
  | 0 => st
  | k+1 =>
    let t := frozenRun I κ caps π i st ω k
    if t.stage = i.val then step I κ caps ω t (π t.history) else t

theorem frozenRun_depends (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω ω' : Sample I)
    (he : ω i = ω' i) (k : ℕ) :
    frozenRun I κ caps π i st ω k = frozenRun I κ caps π i st ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [frozenRun,← ih]
    split
    next ht =>
      apply native_step_tape_local
      intro j hj
      have e : j = i := Fin.ext (hj.trans ht)
      subst j
      exact he
    next ht => rfl

theorem frozenRun_agrees_until (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I) (k : ℕ)
    (h : ∀ j < k, (frozenRun I κ caps π i st ω j).stage = i.val) :
    frozenRun I κ caps π i st ω k = runFrom I κ caps π st ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self k)
    rw [frozenRun,if_pos hk,runFrom,ih (fun j hj => h j (hj.trans (Nat.lt_succ_self k)))]

noncomputable def firstExit (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I) :
    Option (State I) :=
  if h : ∃ k, (frozenRun I κ caps π i st ω k).stage ≠ i.val
  then some (frozenRun I κ caps π i st ω (Nat.find h)) else none

theorem firstExit_depends (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω ω' : Sample I)
    (he : ω i = ω' i) :
    firstExit I κ caps π i st ω = firstExit I κ caps π i st ω' := by
  have E : frozenRun I κ caps π i st ω = frozenRun I κ caps π i st ω' :=
    funext (frozenRun_depends I κ caps π i st ω ω' he)
  unfold firstExit
  simp only [E]

theorem firstExit_witness (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I)
    (t : State I) (ht : firstExit I κ caps π i st ω = some t) :
    ∃ k, runFrom I κ caps π st ω k = t ∧ t.stage ≠ i.val ∧
      ∀ j < k, (runFrom I κ caps π st ω j).stage = i.val := by
  unfold firstExit at ht
  split at ht
  next h =>
    let k := Nat.find h
    have H (j) (hj : j < k) : (frozenRun I κ caps π i st ω j).stage = i.val :=
      not_not.mp (Nat.find_min h hj)
    have E := Option.some.inj ht
    refine ⟨k, (frozenRun_agrees_until I κ caps π i st ω k H).symm.trans E, ?_, ?_⟩
    · rw [← E]
      exact Nat.find_spec h
    · intro j hj
      rw [← frozenRun_agrees_until I κ caps π i st ω j (fun m hm => H m (hm.trans hj))]
      exact H j hj
  next h => simp at ht

theorem firstExit_none_stays (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I)
    (ht : firstExit I κ caps π i st ω = none) (k : ℕ) :
    (runFrom I κ caps π st ω k).stage = i.val := by
  unfold firstExit at ht
  split at ht
  next h => simp at ht
  next h =>
    have H (j) : (frozenRun I κ caps π i st ω j).stage = i.val :=
      not_not.mp (fun e => h ⟨j,e⟩)
    rw [← frozenRun_agrees_until I κ caps π i st ω k (fun j _ => H j)]
    exact H k

theorem firstExit_none_fails (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I)
    (ht : firstExit I κ caps π i st ω = none) : ¬ SuccessFrom I κ caps π st ω := by
  rintro ⟨k,hk,_⟩
  have H := firstExit_none_stays I κ caps π i st ω ht k
  exact (Nat.ne_of_lt i.isLt) (H.symm.trans hk)
 
end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

structure ActiveStage {I : Instance N q} (st : State I) (i : Fin N) (R : Finset (Fin q)) : Prop where
  stage : st.stage = i.val
  unused : st.unused = R
  pendingOld : ∀ j, (st.pending j).isSome → j.val < i.val
  wrongOld : ∀ j ∈ st.wrong, j ≠ i → j.val < i.val ∧ (st.pending j).isSome
  wrongCurrent : i ∈ st.wrong ↔ st.phase = .allocating

def PermanentError {I : Instance N q} (st : State I) (j : Fin N) : Prop :=
  j.val < st.stage ∧ j ∈ st.wrong ∧ st.pending j = none

theorem healthy_active {I : Instance N q} {st : State I} {i : Fin N} {R : Finset (Fin q)}
    (h : IsHealthyEntry I st i.val R) : ActiveStage st i R := by
  rcases h with ⟨stage,phase,_,unused,_,wrong,pending⟩
  refine ⟨stage,unused,pending,fun j hj _ => wrong j hj,?_⟩
  rw [phase]
  exact ⟨fun h => (Nat.lt_irrefl _ (wrong i h).1).elim,by simp⟩

theorem PermanentError.step {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) {st : State I} (a : Action N q) {j : Fin N}
    (h : PermanentError st j) : PermanentError (step I κ caps ω st a) j := by
  rcases h with ⟨hj,hw,hp⟩
  have hn (hs : st.stage < N) : j ≠ (⟨st.stage,hs⟩ : Fin N) := by
    intro e
    simpa [e] using hj
  unfold CausalFailureRank.step
  split
  · exact ⟨hj,hw,hp⟩
  · cases a <;> simp only [State.atStage] <;> (repeat' first | split |
      solve
      | exact ⟨hj,hw,hp⟩
      | simp [PermanentError,State.advance,State.halt,hw,hp,hn,Function.update_of_ne,
          Finset.mem_erase,Finset.mem_insert,Nat.lt_succ_of_lt hj])
    · exact ⟨hj,Finset.mem_insert_of_mem hw,hp⟩
    · rename_i k tmp r he hcap
      have hne : j ≠ k := by
        intro e
        subst k
        rw [hp] at he
        contradiction
      exact ⟨hj,Finset.mem_erase.mpr ⟨hne,hw⟩,by simp [Function.update_of_ne hne,hp]⟩


theorem PermanentError.run {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (π : History I → Action N q) {st : State I} {j : Fin N}
    (h : PermanentError st j) (n : ℕ) :
    PermanentError (runFrom I κ caps π st ω n) j := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step κ caps ω _

theorem PermanentError.fails {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (π : History I → Action N q) {st : State I} {j : Fin N}
    (h : PermanentError st j) : ¬ SuccessFrom I κ caps π st ω := by
  rintro ⟨n,_,hn⟩
  have hw := (h.run κ caps ω π n).2.1
  rw [hn] at hw
  exact Finset.notMem_empty j hw

theorem ActiveStage.halt {I : Instance N q} {st : State I} {i : Fin N} {R : Finset (Fin q)}
    (h : ActiveStage st i R) : ActiveStage st.halt i R :=
  ⟨h.stage,h.unused,h.pendingOld,h.wrongOld,h.wrongCurrent⟩

theorem ActiveStage.pendingCurrent_none {I : Instance N q} {st : State I} {i : Fin N}
    {R : Finset (Fin q)} (h : ActiveStage st i R) : st.pending i = none := by
  cases e : st.pending i
  · rfl
  · have hh := h.pendingOld i (by simp [e])
    exact (Nat.lt_irrefl _ hh).elim

theorem ActiveStage.healthy_after_correct {I : Instance N q} {st : State I} {i : Fin N}
    {R : Finset (Fin q)} (h : ActiveStage st i R) (ha : st.halted = false)
    (hp : st.phase = .reviewing) : IsHealthyEntry I st.advance (i.val+1) R := by
  refine ⟨by simp [State.advance,h.stage],rfl,rfl,h.unused,ha,?_,?_⟩
  · intro j hj
    have hn : j ≠ i := by
      intro e
      subst j
      exact Phase.noConfusion (hp.symm.trans (h.wrongCurrent.mp hj))
    obtain ⟨h₁,h₂⟩ := h.wrongOld j hj hn
    exact ⟨by omega,h₂⟩
  · intro j hj
    have := h.pendingOld j hj
    omega

theorem ActiveStage.healthy_after_commit {I : Instance N q} {st : State I} {i : Fin N}
    {R : Finset (Fin q)} (h : ActiveStage st i R) (ha : st.halted = false)
    (r : Fin q) :
    IsHealthyEntry I
      ({st with unused := st.unused.erase r,
                 pending := Function.update st.pending i (some r)} : State I).advance
      (i.val+1) (R.erase r) := by
  refine ⟨by simp [State.advance,h.stage],rfl,rfl,by simp [State.advance,h.unused],ha,?_,?_⟩
  · intro j hj
    by_cases e : j = i
    · subst j
      exact ⟨by omega,by simp [State.advance]⟩
    · obtain ⟨h₁,h₂⟩ := h.wrongOld j hj e
      exact ⟨by omega,by simpa [State.advance,Function.update_of_ne e] using h₂⟩
  · intro j hj
    by_cases e : j = i
    · subst j
      omega
    · have hJ : (st.pending j).isSome := by simpa [State.advance,Function.update_of_ne e] using hj
      have := h.pendingOld j hJ
      omega

theorem ActiveStage.healthy_after_pay {I : Instance N q} {st : State I} {i : Fin N}
    {R : Finset (Fin q)} (h : ActiveStage st i R) (ha : st.halted = false)
    (r : Fin q) :
    IsHealthyEntry I ({st with unused := st.unused.erase r, wrong := st.wrong.erase i} : State I).advance
      (i.val+1) (R.erase r) := by
  refine ⟨by simp [State.advance,h.stage],rfl,rfl,by simp [State.advance,h.unused],ha,?_,?_⟩
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hj
    obtain ⟨hh,hp⟩ := h.wrongOld j h₂ h₁
    exact ⟨by omega,hp⟩
  · intro j hj
    have := h.pendingOld j hj
    omega

theorem ActiveStage.after_wrong_write {I : Instance N q} {st : State I} {i : Fin N}
    {R : Finset (Fin q)} (h : ActiveStage st i R) :
    ActiveStage ({st with phase := .allocating, wrong := insert i st.wrong} : State I) i R := by
  refine ⟨h.stage,h.unused,h.pendingOld,?_,by simp⟩
  intro j hj hne
  exact h.wrongOld j ((Finset.mem_insert.mp hj).resolve_left hne) hne

theorem ActiveStage.after_execute {I : Instance N q} {st : State I} {i : Fin N}
    {R : Finset (Fin q)} (h : ActiveStage st i R) (j : Fin N) (r : Fin q)
    (hp : st.pending j = some r) :
    ActiveStage ({st with pending := Function.update st.pending j none,
                          wrong := st.wrong.erase j} : State I) i R := by
  have hj := h.pendingOld j (by simp [hp])
  have hij : i ≠ j := by intro e; subst j; exact Nat.lt_irrefl _ hj
  refine ⟨h.stage,h.unused,?_,?_,?_⟩
  · intro k hk
    by_cases hk' : k = j
    · subst k
      simp at hk
    · exact h.pendingOld k (by simpa [Function.update_of_ne hk'] using hk)
  · intro k hk hki
    obtain ⟨hk',hw⟩ := Finset.mem_erase.mp hk
    obtain ⟨hlt,hp⟩ := h.wrongOld k hw hki
    exact ⟨hlt,by simpa [Function.update_of_ne hk'] using hp⟩
  · simpa [Finset.mem_erase,hij] using h.wrongCurrent

theorem native_step_classification (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (i : Fin N) (R : Finset (Fin q))
    (h : ActiveStage st i R) :
    let t := step I κ caps ω st a
    ActiveStage t i R ∨
    (∃ b, a = .write b ∧ b = (ω i).1 ∧ IsHealthyEntry I t (i.val+1) R) ∨
    (∃ r ∈ I.S i ∩ R, a = .commit r ∧ IsHealthyEntry I t (i.val+1) (R.erase r)) ∨
    (a = .decline ∧ PermanentError t i) := by
  have E (f : Fin N → State I) : st.atStage f = f i := by
    unfold State.atStage
    have H : st.stage < N := h.stage ▸ i.isLt
    rw [dif_pos H]
    congr 1
    exact Fin.ext h.stage
  dsimp only
  unfold step
  split
  · exact Or.inl h
  · rename_i nh
    have ha : st.halted = false := Bool.eq_false_iff.mpr nh
    cases a <;> dsimp only
    case stop => exact Or.inl h.halt
    case review =>
      rw [E]
      split
      · exact Or.inl ⟨h.stage,h.unused,h.pendingOld,h.wrongOld,h.wrongCurrent⟩
      · exact Or.inl h.halt
    case write b =>
      rw [E]
      split
      next hb =>
        split
        next he =>
          exact Or.inr (Or.inl ⟨b,rfl,he,h.healthy_after_correct ha hb.1⟩)
        next he =>
          have h' := h.after_wrong_write
          exact Or.inl ⟨h'.stage,h'.unused,h'.pendingOld,h'.wrongOld,h'.wrongCurrent⟩
      next _ => exact Or.inl h.halt
    case commit r =>
      rw [E]
      split
      next hr =>
        have hc : r ∈ I.S i ∩ R := Finset.mem_inter.mpr ⟨hr.2.1,h.unused ▸ hr.2.2⟩
        cases κ <;> dsimp only
        case current =>
          exact Or.inr (Or.inr (Or.inl ⟨r,hc,rfl,h.healthy_after_commit ha r⟩))
        case currentPay =>
          split
          · exact Or.inr (Or.inr (Or.inl ⟨r,hc,rfl,h.healthy_after_pay ha r⟩))
          · exact Or.inl h.halt
      next _ => exact Or.inl h.halt
    case decline =>
      rw [E]
      split
      next he =>
        exact Or.inr (Or.inr (Or.inr ⟨rfl,⟨by simp [State.advance,h.stage],
          h.wrongCurrent.mpr he,h.pendingCurrent_none⟩⟩))
      next _ => exact Or.inl h.halt
    case execute j =>
      split
      next r hr =>
        split
        · have h' := h.after_execute j r hr
          exact Or.inl ⟨h'.stage,h'.unused,h'.pendingOld,h'.wrongOld,h'.wrongCurrent⟩
        · exact Or.inl h.halt
      next _ => exact Or.inl h.halt

theorem native_active_before_exit (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (i : Fin N) (R : Finset (Fin q))
    (h : ActiveStage st i R) (k : ℕ)
    (hk : ∀ l ≤ k, (runFrom I κ caps π st ω l).stage = i.val) :
    ActiveStage (runFrom I κ caps π st ω k) i R := by
  induction k with
  | zero => exact h
  | succ k ih =>
    let t := runFrom I κ caps π st ω k
    have H := native_step_classification I κ caps ω t (π t.history) i R
          (ih (fun l hl => hk l (hl.trans (Nat.le_succ k))))
    have ht := hk (k+1) le_rfl
    change (step I κ caps ω t (π t.history)).stage = i.val at ht
    rcases H with H | ⟨b,hb,hx,H⟩ | ⟨r,hr,hc,H⟩ | ⟨hd,H⟩
    · exact H
    · have hstage := H.1
      omega
    · have hstage := H.1
      omega
    · have hstage := H.1
      omega

theorem native_firstExit_kind (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st t : State I) (ω : Sample I) (i : Fin N) (R : Finset (Fin q))
    (hs : ActiveStage st i R) (he : firstExit I κ caps π i st ω = some t) :
    ∃ k, runFrom I κ caps π st ω (k+1) = t ∧
      (∀ j ≤ k, (runFrom I κ caps π st ω j).stage = i.val) ∧
      ((∃ b, π (runFrom I κ caps π st ω k).history = .write b ∧ b = (ω i).1 ∧
          IsHealthyEntry I t (i.val+1) R) ∨
       (∃ r ∈ I.S i ∩ R, π (runFrom I κ caps π st ω k).history = .commit r ∧
          IsHealthyEntry I t (i.val+1) (R.erase r)) ∨
       (π (runFrom I κ caps π st ω k).history = .decline ∧ PermanentError t i)) := by
  obtain ⟨k,E,hn,HP⟩ := firstExit_witness I κ caps π i st ω t he
  cases k with
  | zero => subst t; exact (hn hs.stage).elim
  | succ k =>
    have H (j) (hj : j ≤ k) := HP j (Nat.lt_succ_of_le hj)
    let u := runFrom I κ caps π st ω k
    have hc := native_step_classification I κ caps ω u (π u.history) i R
      (native_active_before_exit I κ caps π st ω i R hs k H)
    change step I κ caps ω u (π u.history) = t at E
    rw [E] at hc
    exact ⟨k,E,H,hc.resolve_left fun z => hn z.stage⟩

end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

def pendingSlots {I : Instance N q} (st : State I) : Finset (Fin N) :=
  Finset.univ.filter fun j => (st.pending j).isSome

def clearPending {I : Instance N q} (st : State I) (j : Fin N) (r : Fin q) : State I :=
  { st with
    pending := Function.update st.pending j none
    wrong := st.wrong.erase j
    calls := st.calls+1
    history := st.history ++ [.executed j r] }

theorem pendingSlots_clear {I : Instance N q} (st : State I) (j : Fin N) (r : Fin q) :
    pendingSlots (clearPending st j r) = (pendingSlots st).erase j := by
  apply Finset.ext
  intro k
  have H (t : State I) : k ∈ pendingSlots t ↔ (t.pending k).isSome := by
    unfold pendingSlots
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨Finset.mem_univ _,h⟩⟩
  rw [Finset.mem_erase,H,H]
  change ((Function.update st.pending j none k).isSome = true) ↔ _
  by_cases e : k = j
  · subst k
    simp
  · rw [Function.update_of_ne e]
    simp [e]


theorem pendingSlots_drop {I : Instance N q} (st : State I) (j : Fin N) (r : Fin q)
    (h : st.pending j = some r) :
    (pendingSlots (clearPending st j r)).card < (pendingSlots st).card := by
  rw [pendingSlots_clear]
  exact Finset.card_erase_lt_of_mem (by simp [pendingSlots,h])

def executeOnly {I : Instance N q} (caps : Caps N) (st : State I) (j : Fin N) : State I :=
  if st.halted then st else
  match st.pending j with
  | none => st.halt
  | some r => if ((st.calls+1 : ℕ) : ℕ∞) ≤ caps.H then clearPending st j r else st.halt

theorem executeOnly_eq_step {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (j : Fin N) :
    executeOnly caps st j = step I κ caps ω st (.execute j) := by
  unfold executeOnly step
  split
  · rfl
  · dsimp only
    cases hp : st.pending j <;> simp only [hp,clearPending]

def drainExec {I : Instance N q} (caps : Caps N) (π : History I → Action N q)
    (st : State I) : State I :=
  if st.halted then st else
  match π st.history with
  | .execute j =>
    match h : st.pending j with
    | none => st.halt
    | some r =>
      if ((st.calls+1 : ℕ) : ℕ∞) ≤ caps.H then drainExec caps π (clearPending st j r)
      else st.halt
  | _ => st
termination_by (pendingSlots st).card
decreasing_by exact pendingSlots_drop _ _ _ (by assumption)

def SameProbe {I : Instance N q} (a b : State I) : Prop :=
  a.stage = b.stage ∧ a.phase = b.phase ∧ a.reviews = b.reviews ∧
  a.unused = b.unused ∧ pastObs a = pastObs b

theorem SameProbe.refl {I : Instance N q} (a : State I) : SameProbe a a :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem SameProbe.trans {I : Instance N q} {a b c : State I} :
    SameProbe a b → SameProbe b c → SameProbe a c := by
  rintro ⟨a₁,a₂,a₃,a₄,a₅⟩ ⟨b₁,b₂,b₃,b₄,b₅⟩
  exact ⟨a₁.trans b₁,a₂.trans b₂,a₃.trans b₃,a₄.trans b₄,a₅.trans b₅⟩

theorem clearPending_sameProbe {I : Instance N q} (st : State I) (j : Fin N) (r : Fin q) :
    SameProbe st (clearPending st j r) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  simp [clearPending,pastObs,List.map_append,List.sum_append,Event.obsCharge]

theorem drainExec_result {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (ω : Sample I) (st : State I) :
    let t := drainExec caps π st
    (∃ n, t = runFrom I κ caps π st ω n) ∧ SameProbe st t ∧
      (t.halted = true ∨ ∀ j, π t.history ≠ .execute j) := by
  have stopH : st.halted = true →
      (∃ n, st = runFrom I κ caps π st ω n) ∧ SameProbe st st ∧
      (st.halted = true ∨ ∀ j, π st.history ≠ .execute j) :=
    fun ht => ⟨⟨0,rfl⟩,SameProbe.refl _,Or.inl ht⟩
  dsimp only
  rw [drainExec.eq_def]
  split
  next h => exact stopH h
  next h =>
    split
    next j hπ =>
      have base (s) (e : executeOnly caps st j = s) : runFrom I κ caps π st ω 1 = s := by
        simp only [runFrom,hπ,← executeOnly_eq_step,e]
      split
      next hnone =>
        exact ⟨⟨1,(base _ (by simp [executeOnly,h,hnone])).symm⟩,
          SameProbe.refl _,Or.inl rfl⟩
      next r hr =>
        split
        next hcap =>
          have e := base (clearPending st j r) (by simp only [executeOnly,if_neg h,hr,if_pos hcap])
          obtain ⟨⟨k,hk⟩,hprobe,hend⟩ := drainExec_result κ caps π ω (clearPending st j r)
          refine ⟨⟨1+k,?_⟩,(clearPending_sameProbe st j r).trans hprobe,hend⟩
          rw [native_run_add,e]
          exact hk
        next hcap =>
          exact ⟨⟨1,(base _ (by simp only [executeOnly,if_neg h,hr,if_neg hcap])).symm⟩,
            SameProbe.refl _,Or.inl rfl⟩
    all_goals
      refine ⟨⟨0,rfl⟩,SameProbe.refl _,Or.inr ?_⟩
      intro j hj
      exact ‹∀ j, π st.history = Action.execute j → False› j hj
termination_by (pendingSlots st).card
decreasing_by exact pendingSlots_drop _ _ _ (by assumption)

end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

noncomputable def localReviewSpend (I : Instance N q) (i : Fin N)
    (r : List (I.α i) → Option Bool) (x : Bool × (ℕ → I.α i)) : ℝ≥0∞ :=
  ENNReal.ofReal (I.c i) * ((stopTime r x.2 : ℕ∞) : ℝ≥0∞)

noncomputable def localWrong (I : Instance N q) (i : Fin N)
    (r : List (I.α i) → Option Bool) (x : Bool × (ℕ → I.α i)) : ℝ≥0∞ :=
  if decisionOf r x.2 = some x.1 then 0 else 1

theorem J_le_native_local_rule (I : Instance N q) (i : Fin N) (t : ℝ)
    (r : List (I.α i) → Option Bool) :
    J I i t ≤ ∫⁻ x, localReviewSpend I i r x +
      ENNReal.ofReal t * localWrong I i r x ∂(stageLaw I i) := by
  let τ : LocalTest I i := {
    Ω := Unit
    ν := Measure.dirac ()
    rule := fun _ => r
    measurable_rule := by
      intro h a
      by_cases e : r h = a <;> simp [e] }
  refine (iInf_le _ τ).trans_eq ?_
  change (∫⁻ x : Unit × _, _ ∂((Measure.dirac ()).prod (stageLaw I i))) = _ 
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).lintegral_map]
  rfl

theorem J_le_penalty (I : Instance N q) (i : Fin N) (t : ℝ) :
    J I i t ≤ ENNReal.ofReal t := by
  refine (J_le_native_local_rule I i t (fun _ => some false)).trans ?_
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal t ∂(stageLaw I i) := by
      apply lintegral_mono
      intro x
      have ex : ∃ n, ((fun _ : List (I.α i) => some false) (tapePrefix x.2 n)).isSome :=
        ⟨0,rfl⟩
      have hzero : Nat.find ex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' ex (by rfl))
      change localReviewSpend I i (fun _ => some false) x +
        ENNReal.ofReal t * localWrong I i (fun _ => some false) x ≤ ENNReal.ofReal t
      unfold localReviewSpend localWrong stopTime
      rw [dif_pos ex,hzero]
      simp only [Nat.cast_zero, ENat.toENNReal_zero, mul_zero, zero_add]
      split <;> simp
    _ = _ := by simp

/-- Turn the two continuation prices into the exact base charge plus J at the price gap. -/
theorem native_local_penalty_lower (I : Instance N q) (i : Fin N)
    (r : List (I.α i) → Option Bool) (g b : ℝ) (hg : 0 ≤ g) (hgb : g ≤ b) :
    ENNReal.ofReal (g + (J I i (b - g)).toReal) ≤
      ∫⁻ x, localReviewSpend I i r x +
        (if decisionOf r x.2 = some x.1 then ENNReal.ofReal g else ENNReal.ofReal b)
        ∂(stageLaw I i) := by
  have hn : J I i (b-g) ≠ ⊤ :=
    ne_of_lt ((J_le_penalty I i (b-g)).trans_lt ENNReal.ofReal_lt_top)
  rw [ENNReal.ofReal_add hg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hn]
  calc
    _ ≤ ENNReal.ofReal g + ∫⁻ x, localReviewSpend I i r x +
      ENNReal.ofReal (b - g) * localWrong I i r x ∂(stageLaw I i) :=
      add_le_add (le_refl _) (J_le_native_local_rule I i (b-g) r)
    _ = ∫⁻ x, ENNReal.ofReal g + (localReviewSpend I i r x +
      ENNReal.ofReal (b - g) * localWrong I i r x) ∂(stageLaw I i) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = _ := by
      apply lintegral_congr
      intro x
      by_cases hd : decisionOf r x.2 = some x.1
      · simp [localWrong,hd,add_comm]
      · simp only [localWrong,if_neg hd,mul_one]
        rw [add_left_comm, ← ENNReal.ofReal_add hg (sub_nonneg.mpr hgb)]
        congr 2
        ring

end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

inductive ProbeStatus
  | more
  | checked (b : Bool)
  | abandoned
  deriving DecidableEq

def probeStatus {I : Instance N q} (caps : Caps N) (π : History I → Action N q)
    (i : Fin N) (t : State I) : ProbeStatus :=
  if t.halted = true then .abandoned
  else
    match π t.history with
    | .review =>
      if t.phase = .reviewing ∧ (t.reviews : ℕ∞) < caps.Q i ∧
        ((t.calls+1 : ℕ) : ℕ∞) ≤ caps.H then .more else .abandoned
    | .write b =>
      if t.phase = .reviewing ∧ ((t.calls+I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H then
        .checked b else .abandoned
    | _ => .abandoned

def readOne {I : Instance N q} (i : Fin N) (t : State I) (y : I.α i) : State I :=
  { t with
    reviews := t.reviews+1
    calls := t.calls+1
    history := t.history ++ [.obs i y] }

def probeExtend {I : Instance N q} (caps : Caps N) (π : History I → Action N q)
    (i : Fin N) (o : Option (State I)) (y : I.α i) : Option (State I) :=
  o.bind fun t =>
    if probeStatus caps π i t = .more then some (drainExec caps π (readOne i t y))
    else none

def probeRead {I : Instance N q} (caps : Caps N) (π : History I → Action N q)
    (i : Fin N) (st : State I) (ys : List (I.α i)) : Option (State I) :=
  ys.foldl (probeExtend caps π i) (some (drainExec caps π st))

def stageLocalRule {I : Instance N q} (caps : Caps N) (π : History I → Action N q)
    (i : Fin N) (st : State I) (ys : List (I.α i)) : Option Bool :=
  match probeRead caps π i st ys with
  | none => some false
  | some t =>
    match probeStatus caps π i t with
    | .more => none
    | .checked b => some b
    | .abandoned => some false

theorem atStage_same {I : Instance N q} (t : State I) (i : Fin N)
    (h : t.stage = i.val) (f : Fin N → State I) :
    t.atStage f = f i := by
  unfold State.atStage
  rw [dif_pos (h ▸ i.isLt)]
  congr 1
  exact Fin.ext h

theorem probeStatus_more {I : Instance N q} (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (t : State I)
    (h : probeStatus caps π i t = .more) :
    t.halted ≠ true ∧ π t.history = .review ∧ t.phase = .reviewing ∧
      (t.reviews : ℕ∞) < caps.Q i ∧ ((t.calls+1 : ℕ) : ℕ∞) ≤ caps.H := by
  unfold probeStatus at h
  split at h
  · contradiction
  · rename_i hn
    split at h
    · rename_i ha
      split at h
      · exact ⟨hn,ha,by assumption⟩
      · contradiction
    · split at h <;> contradiction
    · contradiction

theorem probeStatus_checked {I : Instance N q} (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (t : State I) (b : Bool)
    (h : probeStatus caps π i t = .checked b) :
    t.halted ≠ true ∧ π t.history = .write b ∧ t.phase = .reviewing ∧
      ((t.calls+I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H := by
  unfold probeStatus at h
  split at h
  · contradiction
  · rename_i hn
    split at h
    · split at h <;> contradiction
    · rename_i b' ha
      split at h
      · cases h
        exact ⟨hn,ha,by assumption⟩
      · contradiction
    · contradiction

theorem native_step_probe_read {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (t : State I) (ω : Sample I)
    (hstage : t.stage = i.val) (h : probeStatus caps π i t = .more) :
    step I κ caps ω t (π t.history) = readOne i t ((ω i).2 t.reviews) := by
  obtain ⟨hhalt,ha,h₁,h₂,h₃⟩ := probeStatus_more caps π i t h
  rw [ha]
  unfold step
  rw [if_neg hhalt]
  dsimp only
  rw [atStage_same t i hstage,if_pos ⟨h₁,h₂,h₃⟩]
  rfl

theorem pastObs_readOne {I : Instance N q} (i : Fin N) (t : State I) (y : I.α i) :
    pastObs (readOne i t y) = pastObs t + I.c i := by
  simp [readOne,pastObs,List.map_append,List.sum_append,Event.obsCharge]

theorem tapePrefix_succ {I : Instance N q} {i : Fin N} (t : ℕ → I.α i) (n : ℕ) :
    tapePrefix t (n+1) = tapePrefix t n ++ [t n] := by
  simp [tapePrefix,List.range_succ,List.map_append]

end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

theorem stage_probe_trace {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I)
    (hstage : st.stage = i.val) (hphase : st.phase = .reviewing) (hzero : st.reviews = 0)
    (n : ℕ) (u : State I)
    (hu : probeRead caps π i st (tapePrefix (ω i).2 n) = some u) :
    (∃ k, runFrom I κ caps π st ω k = u) ∧ u.stage = i.val ∧ u.phase = .reviewing ∧
      u.reviews = n ∧ pastObs u = pastObs st + I.c i * (n : ℝ) ∧
      (u.halted = true ∨ ∀ j, π u.history ≠ .execute j) := by
  induction n generalizing u with
  | zero =>
    change some (drainExec caps π st) = some u at hu
    have e := Option.some.inj hu
    subst u
    obtain ⟨⟨k,he⟩,hp,hend⟩ := drainExec_result κ caps π ω st
    obtain ⟨hs,hp,hr,_,hcost⟩ := hp
    exact ⟨⟨k,he.symm⟩,hs.symm.trans hstage,hp.symm.trans hphase,hr.symm.trans hzero,
      by simpa using hcost.symm,hend⟩
  | succ n ih =>
    rw [tapePrefix_succ] at hu
    simp only [probeRead,List.foldl_append,List.foldl_cons,List.foldl_nil] at hu
    change probeExtend caps π i (probeRead caps π i st (tapePrefix (ω i).2 n)) ((ω i).2 n) =
      some u at hu
    cases hp : probeRead caps π i st (tapePrefix (ω i).2 n) with
    | none => simp [probeExtend,hp] at hu
    | some t =>
      simp only [probeExtend,hp,Option.bind_some] at hu
      split at hu
      next hmore =>
        have e := Option.some.inj hu
        subst u
        obtain ⟨⟨k,he⟩,hst,hpt,hrt,hcost,hend⟩ := ih t hp
        let v := readOne i t ((ω i).2 n)
        obtain ⟨⟨l,hl⟩,same,hlast⟩ := drainExec_result κ caps π ω v
        have hStep := native_step_probe_read κ caps π i t ω hst hmore
        rw [hrt] at hStep
        have hv : runFrom I κ caps π st ω (k+1) = v := by
          rw [runFrom,he,hStep]
        obtain ⟨hstage',hphase',hreview',_,hcost'⟩ := same
        refine ⟨⟨(k+1)+l,?_⟩,hstage'.symm.trans hst,hphase'.symm.trans hpt,?_,?_,hlast⟩
        · rw [native_run_add,hv,hl]
        · simpa only [v,readOne,hrt] using hreview'.symm
        · rw [← hcost']
          change pastObs (readOne i t ((ω i).2 n)) = _
          rw [pastObs_readOne,hcost,Nat.cast_succ]
          ring
      next hstop => simp at hu

theorem probeRead_exists_before_stop {I : Instance N q} (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (a : ℕ → I.α i) (n : ℕ)
    (hs : ∀ k < n, stageLocalRule caps π i st (tapePrefix a k) = none) :
    ∃ t, probeRead caps π i st (tapePrefix a n) = some t := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))
    have h := hs n (Nat.lt_succ_self n)
    unfold stageLocalRule at h
    rw [ht] at h
    have hm : probeStatus caps π i t = .more := by
      cases h' : probeStatus caps π i t <;> simp [h'] at h ⊢
    refine ⟨drainExec caps π (readOne i t (a n)),?_⟩
    rw [tapePrefix_succ]
    simp only [probeRead,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change probeExtend caps π i (probeRead caps π i st (tapePrefix a n)) (a n) = _
    simp [probeExtend,ht,hm]

theorem local_probe_spend_covered {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I)
    {R : Finset (Fin q)} (hs : IsHealthyEntry I st i.val R) :
    localReviewSpend I i (stageLocalRule caps π i st) (ω i) ≤ obsBillFrom I κ caps π st ω := by
  have B (n : ℕ) (hn : ∀ k < n, stageLocalRule caps π i st (tapePrefix (ω i).2 k) = none) :
      ENNReal.ofReal (I.c i) * (n : ℝ≥0∞) ≤ obsBillFrom I κ caps π st ω := by
    obtain ⟨u,hu⟩ := probeRead_exists_before_stop caps π i st (ω i).2 n hn
    obtain ⟨⟨k,hk⟩,_,_,_,hc,_⟩ := stage_probe_trace κ caps π i st ω
      hs.1 hs.2.1 hs.2.2.1 n u hu
    have H := le_iSup (fun k => ENNReal.ofReal (pastObs (runFrom I κ caps π st ω k) -
      pastObs st)) k
    rw [hk,hc,add_sub_cancel_left] at H
    simpa [obsBillFrom,pastObs,ENNReal.ofReal_mul (I.c_pos i).le] using H
  unfold localReviewSpend stopTime
  split
  next h =>
    simp only [ENat.toENNReal_coe]
    apply B
    intro k hk
    have H := Nat.find_min h hk
    cases e : stageLocalRule caps π i st (tapePrefix (ω i).2 k)
    · rfl
    · exact (H (by simp [e])).elim
  next h =>
    simp only [ENat.toENNReal_top]
    have E : ENNReal.ofReal (I.c i) * ⊤ =
        ⨆ n : ℕ, ENNReal.ofReal (I.c i) * (n : ℝ≥0∞) := by
      rw [← ENNReal.mul_iSup]
      rw [ENNReal.iSup_natCast]
    rw [E]
    apply iSup_le
    intro n
    apply B
    intro k hk
    cases e : stageLocalRule caps π i st (tapePrefix (ω i).2 k)
    · rfl
    · exact (h ⟨k,by simp [e]⟩).elim

theorem probe_terminal_state {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I) (ω : Sample I)
    {R : Finset (Fin q)} (hs : IsHealthyEntry I st i.val R)
    (h : ∃ n, (stageLocalRule caps π i st (tapePrefix (ω i).2 n)).isSome) :
    ∃ t k,
      probeRead caps π i st (tapePrefix (ω i).2 (Nat.find h)) = some t ∧
      runFrom I κ caps π st ω k = t ∧ t.stage = i.val ∧ t.phase = .reviewing ∧
      localReviewSpend I i (stageLocalRule caps π i st) (ω i) =
        ENNReal.ofReal (pastObs t - pastObs st) ∧
      (t.halted = true ∨ ∀ j, π t.history ≠ .execute j) ∧
      probeStatus caps π i t ≠ .more := by
  let n := Nat.find h
  have H (k) (hk : k < n) :
      stageLocalRule caps π i st (tapePrefix (ω i).2 k) = none := by
    have H := Nat.find_min h hk
    cases e : stageLocalRule caps π i st (tapePrefix (ω i).2 k)
    · rfl
    · exact (H (by simp [e])).elim
  obtain ⟨t,ht⟩ := probeRead_exists_before_stop caps π i st (ω i).2 n H
  obtain ⟨⟨k,hk⟩,hts,htp,hr,hc,he⟩ := stage_probe_trace κ caps π i st ω
    hs.1 hs.2.1 hs.2.2.1 n t ht
  refine ⟨t,k,ht,hk,hts,htp,?_,he,?_⟩
  · rw [hc,add_sub_cancel_left]
    unfold localReviewSpend stopTime
    rw [dif_pos h]
    simp [n, ENNReal.ofReal_mul (I.c_pos i).le]
  · have H := Nat.find_spec h
    change (stageLocalRule caps π i st (tapePrefix (ω i).2 n)).isSome = true at H
    intro hm
    simp [stageLocalRule,ht,hm] at H

end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

theorem native_step_halted_absorbs {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (h : st.halted = true) :
    step I κ caps ω st a = st := by simp only [step,if_pos h]

theorem native_run_halted_absorbs {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (π : History I → Action N q) (st : State I) (k : ℕ)
    (h : st.halted = true) :
    runFrom I κ caps π st ω k = st := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runFrom,ih,native_step_halted_absorbs κ caps ω _ _ h]

theorem probe_abandoned_step_halt {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (t : State I) (ω : Sample I)
    (hstage : t.stage = i.val) (hphase : t.phase = .reviewing)
    (hdrain : t.halted = true ∨ ∀ j, π t.history ≠ .execute j)
    (hstatus : probeStatus caps π i t = .abandoned) :
    step I κ caps ω t (π t.history) = t.halt := by
  by_cases hh : t.halted = true
  · rw [native_step_halted_absorbs κ caps ω _ _ hh]
    cases t
    cases hh
    rfl
  · have H := hdrain.resolve_left hh
    unfold probeStatus at hstatus
    rw [if_neg hh] at hstatus
    unfold step
    rw [if_neg hh]
    cases a : π t.history <;> (try rw [a] at hstatus) <;> dsimp only at hstatus ⊢
    case review =>
      rw [atStage_same t i hstage]
      split
      · rename_i he
        rw [if_pos he] at hstatus
        contradiction
      · rfl
    case write b =>
      rw [atStage_same t i hstage]
      split
      · rename_i he
        rw [if_pos he] at hstatus
        contradiction
      · rfl
    case commit r => rw [atStage_same t i hstage]; simp [hphase]
    case decline => rw [atStage_same t i hstage]; simp [hphase]
    case execute j => exact (H j a).elim

theorem probe_abandoned_fails {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (t : State I) (ω : Sample I)
    (hstage : t.stage = i.val) (hphase : t.phase = .reviewing)
    (hdrain : t.halted = true ∨ ∀ j, π t.history ≠ .execute j)
    (hstatus : probeStatus caps π i t = .abandoned) :
    ¬ SuccessFrom I κ caps π t ω := by
  rintro ⟨k,hk,hwrong⟩
  cases k with
  | zero =>
    change t.stage = N at hk
    exact (Nat.ne_of_lt i.isLt) (hstage.symm.trans hk)
  | succ k =>
    have H : runFrom I κ caps π t ω 1 = t.halt :=
      probe_abandoned_step_halt κ caps π i t ω hstage hphase hdrain hstatus
    rw [show k+1 = 1+k by omega,native_run_add,H,native_run_halted_absorbs κ caps ω π _ _ rfl] at hk
    exact (Nat.ne_of_lt i.isLt) (hstage.symm.trans hk)

theorem native_step_allocating_phase {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (halloc : st.phase = .allocating)
    (hstage : (step I κ caps ω st a).stage = st.stage) :
    (step I κ caps ω st a).phase = .allocating := by
  by_cases hh : st.halted = true
  · simpa only [native_step_halted_absorbs κ caps ω st a hh] using halloc
  · simp only [step,if_neg hh] at hstage ⊢
    cases a <;> dsimp only at hstage ⊢
    case review =>
      simp [State.atStage,State.halt,halloc]
    case write b =>
      simp [State.atStage,State.halt,halloc]
    case stop => exact halloc
    case execute j =>
      split
      · split <;> exact halloc
      · exact halloc
    case decline =>
      by_cases hi : st.stage < N
      · simp [State.atStage,hi,halloc,State.advance] at hstage
      · simp [State.atStage,hi,State.halt,halloc]
    case commit r =>
      by_cases hi : st.stage < N
      · simp only [State.atStage,dif_pos hi]
        by_cases hc : st.phase = .allocating ∧ r ∈ I.S ⟨st.stage,hi⟩ ∧ r ∈ st.unused
        · simp only [State.atStage,dif_pos hi,if_pos hc] at hstage
          rw [if_pos hc]
          cases κ <;> dsimp only at hstage ⊢
          case current => simp [State.advance] at hstage
          case currentPay =>
            by_cases hcap : ((st.calls+1 : ℕ) : ℕ∞) ≤ caps.H
            · simp only [if_pos hcap,State.advance] at hstage
              omega
            · rw [if_neg hcap]
              exact halloc
        · rw [if_neg hc]
          exact halloc
      · simp [State.atStage,hi,State.halt,halloc]


theorem native_run_allocating_phase {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (π : History I → Action N q) (st : State I) (k : ℕ)
    (halloc : st.phase = .allocating)
    (hstage : ∀ l ≤ k, (runFrom I κ caps π st ω l).stage = st.stage) :
    (runFrom I κ caps π st ω k).phase = .allocating := by
  induction k with
  | zero => exact halloc
  | succ k ih =>
    let t := runFrom I κ caps π st ω k
    have H := hstage (k+1) le_rfl
    change (step I κ caps ω t (π t.history)).stage = st.stage at H
    exact native_step_allocating_phase κ caps ω _ _
      (ih (fun l hl => hstage l (hl.trans (Nat.le_succ k))))
      (H.trans (hstage k (Nat.le_succ k)).symm)

theorem allocating_write_no_advance {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (b : Bool) (hc : st.phase = .allocating) :
    (step I κ caps ω st (.write b)).stage = st.stage := by
  unfold step
  split
  · rfl
  · dsimp only
    simp [State.atStage,State.halt,hc]

theorem native_allocating_exit {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st t : State I) (ω : Sample I)
    (R : Finset (Fin q)) (hs : ActiveStage st i R) (hp : st.phase = .allocating)
    (ht : firstExit I κ caps π i st ω = some t) :
    ∃ k, runFrom I κ caps π st ω k = t ∧
      ((∃ r ∈ I.S i ∩ R, IsHealthyEntry I t (i.val+1) (R.erase r)) ∨ PermanentError t i) := by
  obtain ⟨k,hk,H,he⟩ := native_firstExit_kind I κ caps π st t ω i R hs ht
  refine ⟨k+1,hk,?_⟩
  rcases he with ⟨b,hb,hx,he⟩ | ⟨r,hr,_,he⟩ | ⟨_,he⟩
  · let u := runFrom I κ caps π st ω k
    have ha := native_run_allocating_phase κ caps ω π st k hp
      (fun l hl => (H l hl).trans hs.stage.symm)
    have hout := allocating_write_no_advance κ caps ω u b ha
    change π u.history = .write b at hb
    change step I κ caps ω u (π u.history) = t at hk
    rw [← hb,hk,H k le_rfl] at hout
    have hh := he.1
    omega
  · exact Or.inl ⟨r,hr,he⟩
  · exact Or.inr he

end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK

theorem lintegral_prefix_add_lower
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    (total : α × β → ℝ≥0∞) (spent lower : α → ℝ≥0∞)
    (future : α → β → ℝ≥0∞)
    (htotal : Measurable total)
    (hpoint : ∀ a b, spent a + future a b ≤ total (a,b))
    (hlower : ∀ a, lower a ≤ ∫⁻ b, future a b ∂ν) :
    (∫⁻ a, spent a + lower a ∂μ) ≤ ∫⁻ z, total z ∂(μ.prod ν) := by
  rw [lintegral_prod total htotal.aemeasurable]
  apply lintegral_mono
  intro a
  calc
    spent a + lower a ≤ spent a + ∫⁻ b, future a b ∂ν := add_le_add (le_refl _) (hlower a)
    _ = ∫⁻ b, spent a + future a b ∂ν := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono (hpoint a)

/-- A finite family of independent coordinates can be split at a deterministic cut. -/
theorem lintegral_pi_split
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p]
    (f : (∀ i, X i) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂(Measure.pi μ)) =
      ∫⁻ u : (∀ i : Subtype p, X i),
        (∫⁻ v : (∀ i : {i // ¬ p i}, X i),
          f ((MeasurableEquiv.piEquivPiSubtypeProd X p).symm (u,v))
          ∂(Measure.pi fun j : {i // ¬ p i} => μ j)) ∂(Measure.pi fun j : Subtype p => μ j) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  have he := (measurePreserving_piEquivPiSubtypeProd μ p).symm e
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding f]
  exact lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable

/-- A continuation selected by the current coordinate can be bounded by its unconditional
expectation if the continuation itself never reads that coordinate. The selected state need not
be independent of the current coordinate. -/
theorem lintegral_oneCoordinate_continuation_lower_succ
    {n : ℕ} {X : Fin (n+1) → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin (n+1)) {S : Type*}
    (total : (∀ j, X j) → ℝ≥0∞) (spent lower : X i → ℝ≥0∞)
    (next : X i → S) (cont : S → (∀ j, X j) → ℝ≥0∞)
    (htotal : Measurable total) (hcont : ∀ s, Measurable (cont s))
    (hindep : ∀ s x y, (∀ j, j ≠ i → x j = y j) → cont s x = cont s y)
    (hpoint : ∀ x, spent (x i) + cont (next (x i)) x ≤ total x)
    (hbound : ∀ a, lower a ≤ ∫⁻ x, cont (next a) x ∂(Measure.pi μ)) :
    (∫⁻ a, spent a + lower a ∂(μ i)) ≤ ∫⁻ x, total x ∂(Measure.pi μ) := by
  let e := MeasurableEquiv.piFinSuccAbove X i
  let ν := Measure.pi fun j => μ (i.succAbove j)
  have he := (measurePreserving_piFinSuccAbove μ i).symm e
  have at_i (a : X i) (v : ∀ j, X (i.succAbove j)) : e.symm (a,v) i = a := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have away (a a' : X i) (v : ∀ j, X (i.succAbove j)) :
      ∀ j, j ≠ i → e.symm (a,v) j = e.symm (a',v) j := by
    refine i.forall_iff_succAbove.2 ⟨fun h => False.elim (h rfl), fun j _ => ?_⟩
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hslice (s : S) (a : X i) :
      (∫⁻ x, cont s x ∂(Measure.pi μ)) = ∫⁻ v, cont s (e.symm (a,v)) ∂ν := by
    rw [← he.lintegral_comp_emb e.symm.measurableEmbedding (cont s)]
    rw [lintegral_prod (fun z => cont s (e.symm z)) ((hcont s).comp e.symm.measurable).aemeasurable]
    calc
      _ = ∫⁻ _ : X i, (∫⁻ v, cont s (e.symm (a,v)) ∂ν) ∂(μ i) := by
        apply lintegral_congr
        intro a'
        apply lintegral_congr
        intro v
        exact hindep s _ _ (away a' a v)
      _ = _ := by simp
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding total]
  refine lintegral_prefix_add_lower (μ i) ν (fun z => total (e.symm z))
    spent lower (fun a v => cont (next a) (e.symm (a,v)))
    (htotal.comp e.symm.measurable) ?_ ?_
  · intro a v
    simpa only [at_i] using hpoint (e.symm (a,v))
  · intro a
    rw [← hslice (next a) a]
    exact hbound a

theorem lintegral_oneCoordinate_continuation_lower
    {N : ℕ} {X : Fin N → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin N) {S : Type*}
    (total : (∀ j, X j) → ℝ≥0∞) (spent lower : X i → ℝ≥0∞)
    (next : X i → S) (cont : S → (∀ j, X j) → ℝ≥0∞)
    (htotal : Measurable total) (hcont : ∀ s, Measurable (cont s))
    (hindep : ∀ s x y, (∀ j, j ≠ i → x j = y j) → cont s x = cont s y)
    (hpoint : ∀ x, spent (x i) + cont (next (x i)) x ≤ total x)
    (hbound : ∀ a, lower a ≤ ∫⁻ x, cont (next a) x ∂(Measure.pi μ)) :
    (∫⁻ a, spent a + lower a ∂(μ i)) ≤ ∫⁻ x, total x ∂(Measure.pi μ) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact @lintegral_oneCoordinate_continuation_lower_succ n X _ μ _ i S
      total spent lower next cont htotal hcont hindep hpoint hbound

end NativeLowerPK
end CausalFailureRank

end

section
open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

def actionCode : Action N q → ℕ × ℕ
  | .review => (0,0)
  | .write b => (if b then 2 else 1,0)
  | .commit r => (3,r.val)
  | .decline => (4,0)
  | .execute j => (5,j.val)
  | .stop => (6,0)

instance actionCountable : Countable (Action N q) := by
  apply Function.Injective.countable (f := actionCode)
  intro a b h
  cases a <;> cases b <;> simp_all [actionCode,Fin.ext_iff] <;> (try split at h) <;> (try split at h) <;> simp_all <;> omega

def eventCode (I : Instance N q) :
    Event I → (Sigma I.α) ⊕ (ℕ × Fin N × (Bool ⊕ Fin q))
  | .obs i a => .inl ⟨i,a⟩
  | .wrote i b => .inr (0,i,.inl b)
  | .report i b => .inr (1,i,.inl b)
  | .committed i r => .inr (2,i,.inr r)
  | .declined i => .inr (3,i,.inl false)
  | .executed i r => .inr (4,i,.inr r)

instance eventCountable (I : Instance N q) : Countable (Event I) := by
  apply Function.Injective.countable (f := eventCode I)
  intro a b h
  cases a <;> cases b <;> simp_all [eventCode]

instance phaseCountable : Countable Phase := by
  let code : Phase → Bool := fun p => match p with
    | .reviewing => false
    | .allocating => true
  apply Function.Injective.countable (f := code)
  intro p q h
  cases p <;> cases q <;> simp_all [code]

def stateCode (I : Instance N q) (st : State I) :=
  (st.stage,st.phase,st.reviews,st.unused,st.pending,st.wrong,st.calls,st.halted,st.history)

instance stateCountable (I : Instance N q) : Countable (State I) := by
  apply Function.Injective.countable (f := stateCode I)
  intro x y h
  cases x
  cases y
  simp_all [stateCode]

end NativeLowerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

instance stateMeas {I : Instance N q} : MeasurableSpace (State I) := ⊤
instance stateDiscrete {I : Instance N q} : DiscreteMeasurableSpace (State I) := ⟨fun _ => trivial⟩
instance actionMeas : MeasurableSpace (Action N q) := ⊤
instance actionDiscrete : DiscreteMeasurableSpace (Action N q) := ⟨fun _ => trivial⟩

theorem measurable_select_countable {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace B]
    {s : Ω → A} (hs : Measurable s) (f : A → Ω → B)
    (hf : ∀ a, Measurable (f a)) : Measurable (fun x => f (s x) x) := by
  intro u hu
  have E : (fun x => f (s x) x) ⁻¹' u =
      ⋃ a, s ⁻¹' {a} ∩ f a ⁻¹' u := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨s x,rfl,h⟩, fun ⟨_,e,h⟩ => e.symm ▸ h⟩
  rw [E]
  exact MeasurableSet.iUnion fun a => (hs (measurableSet_singleton a)).inter (hf a hu)

theorem measurable_native_step_fixed (I : Instance N q) (κ : Contract) (caps : Caps N)
    (st : State I) (a : Action N q) :
    Measurable (fun ω : Sample I => step I κ caps ω st a) := by
  unfold step
  split
  · exact measurable_const
  · cases a <;> simp only [State.atStage] <;> (repeat' first | split | exact measurable_const)
    · rename_i hhalts hi hlegal
      let i : Fin N := ⟨st.stage,hi⟩
      let f (y : I.α i) : State I := {
        st with
        reviews := st.reviews + 1
        calls := st.calls + 1
        history := st.history ++ [.obs i y] }
      exact (measurable_of_countable f).comp
        ((measurable_pi_apply st.reviews).comp (measurable_snd.comp (measurable_pi_apply i)))
    · rename_i hhalts b hi hlegal
      let i : Fin N := ⟨st.stage,hi⟩
      let f (x : Bool) : State I :=
        let t : State I :=
          { st with
            calls := st.calls + I.normalCalls i
            history := st.history ++ [Event.wrote i b, Event.report i x] }
        if b = x then t.advance else { t with phase := .allocating, wrong := insert i st.wrong }
      exact (measurable_of_countable f).comp (measurable_fst.comp (show Measurable (fun ω : Sample I => ω i) from measurable_pi_apply i))


theorem measurable_native_run (I : Instance N q) (κ : Contract) (caps : Caps N)
    {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Sample I) (hω : Measurable ω)
    (π : Ω → History I → Action N q) (hπ : ∀ h, Measurable (fun x => π x h))
    (st : State I) (k : ℕ) :
    Measurable (fun x => runFrom I κ caps (π x) st (ω x) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [runFrom]
    refine measurable_select_countable ih (fun t x => step I κ caps (ω x) t (π x t.history)) ?_
    intro t
    refine measurable_select_countable (hπ t.history) (fun a x => step I κ caps (ω x) t a) ?_
    intro a
    exact (measurable_native_step_fixed I κ caps t a).comp hω

theorem measurable_native_obsBill (I : Instance N q) (κ : Contract) (caps : Caps N)
    {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Sample I) (hω : Measurable ω)
    (π : Ω → History I → Action N q) (hπ : ∀ h, Measurable (fun x => π x h))
    (st : State I) : Measurable (fun x => obsBillFrom I κ caps (π x) st (ω x)) := by
  unfold obsBillFrom
  apply Measurable.iSup
  intro k
  let f (t : State I) := ENNReal.ofReal ((t.history.map Event.obsCharge).sum -
    (st.history.map Event.obsCharge).sum)
  exact (measurable_of_countable f).comp (measurable_native_run I κ caps ω hω π hπ st k)

theorem measurableSet_native_success (I : Instance N q) (κ : Contract) (caps : Caps N)
    {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Sample I) (hω : Measurable ω)
    (π : Ω → History I → Action N q) (hπ : ∀ h, Measurable (fun x => π x h))
    (st : State I) : MeasurableSet {x | SuccessFrom I κ caps (π x) st (ω x)} := by
  have E : {x | SuccessFrom I κ caps (π x) st (ω x)} =
      ⋃ k, (fun x => runFrom I κ caps (π x) st (ω x) k) ⁻¹' {t | t.stage = N ∧ t.wrong = ∅} := by
    ext x
    simp [SuccessFrom]
  rw [E]
  exact MeasurableSet.iUnion fun k => measurable_native_run I κ caps ω hω π hπ st k (by trivial)

theorem measurable_native_penalty (I : Instance N q) (κ : Contract) (caps : Caps N)
    {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Sample I) (hω : Measurable ω)
    (π : Ω → History I → Action N q) (hπ : ∀ h, Measurable (fun x => π x h))
    (st : State I) (lam : ℝ) :
    Measurable (fun x => nativePenalty I κ caps (π x) st lam (ω x)) := by
  apply (measurable_native_obsBill I κ caps ω hω π hπ st).add
  apply measurable_const.mul
  exact Measurable.ite (measurableSet_native_success I κ caps ω hω π hπ st)
    measurable_const measurable_const

end NativeLowerPK
end CausalFailureRank

end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

theorem J_mono (I : Instance N q) (i : Fin N) : Monotone (J I i) := by
  intro t u h
  unfold J
  apply iInf_mono
  intro τ
  apply lintegral_mono
  intro w
  exact add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _) _

theorem J_increment (I : Instance N q) (i : Fin N) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    J I i u ≤ J I i t + ENNReal.ofReal (u-t) := by
  unfold J
  rw [ENNReal.iInf_add]
  apply iInf_mono
  intro τ
  let G (w : τ.Ω × (Bool × (ℕ → I.α i))) :=
    ENNReal.ofReal (I.c i) * (stopTime (τ.rule w.1) w.2.2 : ENNReal) +
        ENNReal.ofReal t * (if decisionOf (τ.rule w.1) w.2.2 = some w.2.1 then 0 else 1)
  let μ := τ.ν.prod (stageLaw I i)
  have R : (∫⁻ w, G w ∂μ) + ENNReal.ofReal (u-t) =
      ∫⁻ w, G w + ENNReal.ofReal (u-t) ∂μ := by
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  change _ ≤ (∫⁻ w, G w ∂μ) + ENNReal.ofReal (u-t)
  rw [R]
  apply lintegral_mono
  intro w
  unfold G
  by_cases hw : decisionOf (τ.rule w.1) w.2.2 = some w.2.1
  · simp [hw]
  · simp only [hw,if_false,mul_one,add_assoc]
    rw [← ENNReal.ofReal_add ht (sub_nonneg.mpr h)]
    rw [show t+(u-t)=u by ring]

theorem J_real_mono (I : Instance N q) (i : Fin N) {t u : ℝ} (h : t ≤ u) :
    (J I i t).toReal ≤ (J I i u).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (J_le_penalty I i u)) (J_mono I i h)

theorem J_real_increment (I : Instance N q) (i : Fin N) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    (J I i u).toReal ≤ (J I i t).toReal + (u-t) := by
  have H := J_increment I i ht h
  have E := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (J_le_penalty I i t)
  have H' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨E,ENNReal.ofReal_ne_top⟩) H
  rwa [ENNReal.toReal_add E ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at H'

theorem J_at_zero (I : Instance N q) (i : Fin N) : J I i 0 = 0 := by
  simpa using J_le_penalty I i 0

end NativeLowerPK
end CausalFailureRank
end

section
open scoped ENNReal Classical BigOperators
set_option autoImplicit false
namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

theorem G_range (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ G I i R lam ∧ G I i R lam ≤ lam := by
  rw [G.eq_def]
  split
  next h =>
    refine ⟨le_min hlam (add_nonneg (G_range I (i+1) R lam hlam).1 ENNReal.toReal_nonneg),min_le_left _ _⟩
  next h => exact ⟨le_rfl,hlam⟩
termination_by N-i
decreasing_by omega

theorem badCont_le_lam (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    Gb I i R lam ≤ lam := by
  unfold Gb badCont
  split
  next H =>
    obtain ⟨r,hr⟩ := H
    exact (Finset.inf'_le _ hr).trans (G_range I (i.val+1) (R.erase r) lam hlam).2
  next H => exact le_rfl

theorem good_le_bad_of_antitone (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam)
    (H : Antitone fun R' : Finset (Fin q) => G I (i.val+1) R' lam) :
    G I (i.val+1) R lam ≤ Gb I i R lam := by
  unfold Gb badCont
  split
  next h => exact Finset.le_inf' _ _ (fun r _ => H (Finset.erase_subset _ _))
  next h => exact (G_range I _ R lam hlam).2

theorem bad_antitone_of_good (I : Instance N q) (i : Fin N) (lam : ℝ) (hlam : 0 ≤ lam)
    (H : Antitone fun R' : Finset (Fin q) => G I (i.val+1) R' lam) :
    Antitone fun R' : Finset (Fin q) => Gb I i R' lam := by
  intro R R' hs
  change Gb I i R' lam ≤ Gb I i R lam
  unfold Gb badCont
  by_cases hn : (I.S i ∩ R).Nonempty
  · have hs' : I.S i ∩ R ⊆ I.S i ∩ R' :=
      fun r hr => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,hs (Finset.mem_inter.mp hr).2⟩
    have hn' := hn.mono hs'
    rw [dif_pos hn,dif_pos hn']
    apply Finset.le_inf'
    intro r hr
    refine (Finset.inf'_le _ (hs' hr)).trans (H ?_)
    exact Finset.erase_subset_erase _ hs
  · rw [dif_neg hn]
    exact badCont_le_lam I i R' lam hlam

theorem continuation_joint_mono (I : Instance N q) (i : Fin N) {g g' b b' : ℝ}
    (hg : g ≤ g') (hb : b ≤ b') (hgb : g' ≤ b') :
    g+(J I i (b-g)).toReal ≤ g'+(J I i (b'-g')).toReal := by
  have H := J_real_mono I i (sub_le_sub_right hb g)
  have L := J_real_increment I i (sub_nonneg.mpr hgb) (sub_le_sub_left hg b')
  linarith

theorem G_antitone (I : Instance N q) (i : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    Antitone fun R : Finset (Fin q) => G I i R lam := by
  intro R R' hs
  change G I i R' lam ≤ G I i R lam
  by_cases hi : i < N
  · let j : Fin N := ⟨i,hi⟩
    have H := G_antitone I (i+1) lam hlam
    have Gg := H hs
    have Gc := bad_antitone_of_good I j lam hlam H hs
    have hGoodBad := good_le_bad_of_antitone I j R lam hlam H
    rw [G.eq_def I i R' lam,G.eq_def I i R lam,dif_pos hi,dif_pos hi]
    apply min_le_min le_rfl
    exact continuation_joint_mono I j Gg Gc hGoodBad
  · rw [G.eq_def I i R' lam,G.eq_def I i R lam,dif_neg hi,dif_neg hi]
termination_by N-i
decreasing_by omega

theorem G_Gb_range (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ G I (i.val+1) R lam ∧ G I (i.val+1) R lam ≤ Gb I i R lam ∧ Gb I i R lam ≤ lam :=
  ⟨(G_range I _ R lam hlam).1,good_le_bad_of_antitone I i R lam hlam (G_antitone I _ lam hlam),
    badCont_le_lam I i R lam hlam⟩

end NativeLowerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

noncomputable def continuationPenalty (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (lam : ℝ) : Option (State I) → Sample I → ℝ≥0∞
  | none => fun _ => ENNReal.ofReal lam
  | some t => nativePenalty I κ caps π t lam

/-- All the local control semantics needed by the probabilistic lower bound. The exit only uses
the tape currently being read. If there is no healthy exit, the run must pay for its failure. -/
structure StageReduction (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) where
  rule : List (I.α i) → Option Bool
  next : Bool × (ℕ → I.α i) → Option (State I)
  exit : ∀ a t, next a = some t →
    if decisionOf rule a.2 = some a.1 then IsHealthyEntry I t (i.val + 1) R
    else ∃ r ∈ I.S i ∩ R, IsHealthyEntry I t (i.val + 1) (R.erase r)
  pointwise : ∀ ω : Sample I, localReviewSpend I i rule (ω i) +
    continuationPenalty I κ caps π lam (next (ω i)) ω ≤ nativePenalty I κ caps π st lam ω

theorem lower_from_stage_reduction (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ)
    (D : StageReduction I κ caps π st i R lam) (g b : ℝ)
    (hg : 0 ≤ g) (hgb : g ≤ b) (hbl : b ≤ lam)
    (hgood : ∀ t, IsHealthyEntry I t (i.val+1) R →
      ENNReal.ofReal g ≤ ∫⁻ ω, nativePenalty I κ caps π t lam ω ∂(tapeLaw I))
    (hbad : ∀ r ∈ I.S i ∩ R, ∀ t, IsHealthyEntry I t (i.val+1) (R.erase r) →
      ENNReal.ofReal b ≤ ∫⁻ ω, nativePenalty I κ caps π t lam ω ∂(tapeLaw I)) :
    ENNReal.ofReal (g + (J I i (b - g)).toReal) ≤
      ∫⁻ ω, nativePenalty I κ caps π st lam ω ∂(tapeLaw I) := by
  let lower (a : Bool × (ℕ → I.α i)) :=
    if decisionOf D.rule a.2 = some a.1 then ENNReal.ofReal g else ENNReal.ofReal b
  refine (native_local_penalty_lower I i D.rule g b hg hgb).trans ?_
  have hmeas (t : State I) : Measurable (nativePenalty I κ caps π t lam) :=
    measurable_native_penalty I κ caps id measurable_id (fun _ => π)
      (fun _ => measurable_const) t lam
  have H (a : Bool × (ℕ → I.α i)) (t : State I) (h : D.next a = some t) :
      t.stage = i.val+1 := by
    have H := D.exit a t h
    split at H
    · exact H.1
    · obtain ⟨_,_,Ht⟩ := H
      exact Ht.1
  unfold tapeLaw
  refine lintegral_oneCoordinate_continuation_lower (stageLaw I) i
    (nativePenalty I κ caps π st lam) (localReviewSpend I i D.rule) lower D.next
    (fun s => if s ∈ Set.range D.next then continuationPenalty I κ caps π lam s else fun _ => 0)
    (hmeas st) ?_ ?_ ?_ ?_
  · intro s
    by_cases h : s ∈ Set.range D.next
    · rw [if_pos h]
      cases s with
      | none => exact measurable_const
      | some t => exact hmeas t
    · rw [if_neg h]
      exact measurable_const
  · intro s x y hxy
    by_cases h : s ∈ Set.range D.next
    · rw [if_pos h]
      cases s with
      | none => rfl
      | some t =>
        obtain ⟨a,ha⟩ := h
        have hst := H a t ha
        apply native_penalty_suffix
        intro j hj
        exact hxy j (by
          intro hji
          subst j
          omega)
    · rw [if_neg h]
  · intro ω
    rw [if_pos (show D.next (ω i) ∈ Set.range D.next from ⟨ω i,rfl⟩)]
    exact D.pointwise ω
  · intro a
    rw [if_pos (show D.next a ∈ Set.range D.next from ⟨a,rfl⟩)]
    cases h : D.next a with
    | none =>
      change lower a ≤ ∫⁻ _ : Sample I, ENNReal.ofReal lam ∂(tapeLaw I)
      simp only [lintegral_const, measure_univ,mul_one]
      unfold lower
      split
      · exact ENNReal.ofReal_le_ofReal (hgb.trans hbl)
      · exact ENNReal.ofReal_le_ofReal hbl
    | some t =>
      change lower a ≤ ∫⁻ ω, nativePenalty I κ caps π t lam ω ∂(tapeLaw I)
      have hd := D.exit a t h
      by_cases e : decisionOf D.rule a.2 = some a.1
      · simpa only [lower,if_pos e] using hgood t (by simpa only [if_pos e] using hd)
      · obtain ⟨r,hr,ht⟩ := by simpa only [if_neg e] using hd
        simpa only [lower,if_neg e] using hbad r hr t ht

theorem native_lower_induct (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (reduce : ∀ i : Fin N, ∀ st R, IsHealthyEntry I st i.val R →
      Nonempty (StageReduction I κ caps π st i R lam))
    (i : ℕ) (st : State I) (R : Finset (Fin q)) (hs : IsHealthyEntry I st i R) :
    ENNReal.ofReal (G I i R lam) ≤
      ∫⁻ ω, nativePenalty I κ caps π st lam ω ∂(tapeLaw I) := by
  by_cases hi : i < N
  · let j : Fin N := ⟨i,hi⟩
    obtain ⟨D⟩ := reduce j st R hs
    obtain ⟨hg,hgb,hbl⟩ := G_Gb_range I j R lam hlam
    have H := lower_from_stage_reduction I κ caps π st j R lam D
      (G I (i+1) R lam) (Gb I j R lam) hg hgb hbl
      (fun t ht => native_lower_induct I κ caps π lam hlam reduce (i+1) t R ht)
      (fun r hr t ht => by
        have hmin : Gb I j R lam ≤ G I (i+1) (R.erase r) lam := by
          unfold Gb badCont
          rw [dif_pos (show (I.S j ∩ R).Nonempty from ⟨r,hr⟩)]
          exact Finset.inf'_le _ hr
        exact (ENNReal.ofReal_le_ofReal hmin).trans
          (native_lower_induct I κ caps π lam hlam reduce (i+1) t (R.erase r) ht))
    rw [G.eq_def,dif_pos hi]
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans H
  · rw [G.eq_def,dif_neg hi,ENNReal.ofReal_zero]
    exact bot_le
termination_by N-i
decreasing_by all_goals omega

end NativeLowerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeLowerPK
variable {N q : ℕ}

def writeAfterProbe {I : Instance N q} (i : Fin N) (t : State I) (b x : Bool) : State I :=
  let v : State I :=
    { t with
      calls := t.calls + I.normalCalls i
      history := t.history ++ [.wrote i b, .report i x] }
  if b = x then v.advance else { v with phase := .allocating, wrong := insert i t.wrong }

theorem writeAfterProbe_eq_step {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (t : State I) (ω : Sample I)
    (b : Bool) (hst : t.stage = i.val) (hb : probeStatus caps π i t = .checked b) :
    step I κ caps ω t (π t.history) = writeAfterProbe i t b (ω i).1 := by
  obtain ⟨hh,hπ,hp,hcap⟩ := probeStatus_checked caps π i t b hb
  rw [hπ]
  unfold step
  rw [if_neg hh]
  dsimp only
  rw [atStage_same t i hst,if_pos ⟨hp,hcap⟩]
  rfl

theorem afterProbe_good {I : Instance N q} (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (t : State I) (R : Finset (Fin q))
    (b x : Bool) (hs : ActiveStage t i R) (hb : probeStatus caps π i t = .checked b)
    (he : b = x) : IsHealthyEntry I (writeAfterProbe i t b x) (i.val+1) R := by
  obtain ⟨hh,_,hp,_⟩ := probeStatus_checked caps π i t b hb
  unfold writeAfterProbe
  rw [if_pos he]
  exact hs.healthy_after_correct (Bool.eq_false_iff.mpr hh) hp

theorem afterProbe_bad {I : Instance N q}
    (i : Fin N) (t : State I) (R : Finset (Fin q)) (b x : Bool) (hs : ActiveStage t i R)
    (he : b ≠ x) :
    ActiveStage (writeAfterProbe i t b x) i R ∧ (writeAfterProbe i t b x).phase = .allocating := by
  unfold writeAfterProbe
  rw [if_neg he]
  have h := hs.after_wrong_write
  exact ⟨⟨h.stage,h.unused,h.pendingOld,h.wrongOld,h.wrongCurrent⟩,rfl⟩

theorem native_run_active_if_sameStage {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st u : State I) (ω : Sample I)
    (R : Finset (Fin q)) (k : ℕ) (hs : ActiveStage st i R)
    (hu : runFrom I κ caps π st ω k = u) (hi : u.stage = i.val) :
    ActiveStage u i R := by
  rw [← hu]
  apply native_active_before_exit I κ caps π st ω i R hs k
  intro l hl
  have H := native_run_stage_mono I κ caps π st ω l
  have H' := native_run_stage_mono I κ caps π (runFrom I κ caps π st ω l) ω (k-l)
  rw [← native_run_add,Nat.add_sub_of_le hl,hu,hi] at H'
  rw [hs.stage] at H
  exact H'.antisymm H

noncomputable def fillStage {I : Instance N q} (i : Fin N) (a : Bool × (ℕ → I.α i)) :
    Sample I :=
  Function.update (fun j => (false, fun _ => (I.P j false).support_nonempty.choose)) i a

@[simp] theorem fillStage_eq {I : Instance N q} (i : Fin N) (a : Bool × (ℕ → I.α i)) :
    fillStage i a i = a := by simp [fillStage]

noncomputable def cleanExit {I : Instance N q} (i : Fin N) :
    Option (State I) → Option (State I)
  | none => none
  | some t => if PermanentError t i then none else some t

noncomputable def probeNext {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I)
    (a : Bool × (ℕ → I.α i)) : Option (State I) :=
  if h : ∃ n, (stageLocalRule caps π i st (tapePrefix a.2 n)).isSome then
    match probeRead caps π i st (tapePrefix a.2 (Nat.find h)) with
    | none => none
    | some t =>
      match probeStatus caps π i t with
      | .checked b =>
        let v := writeAfterProbe i t b a.1
        if b = a.1 then some v
        else cleanExit i (firstExit I κ caps π i v (fillStage i a))
      | _ => none
  else none


theorem native_cost_after_exit {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st t u : State I) (ω : Sample I)
    (k l : ℕ) (lam : ℝ) (spend : ℝ≥0∞)
    (hk : runFrom I κ caps π st ω k = t) (hl : runFrom I κ caps π t ω l = u)
    (hc : spend = ENNReal.ofReal (pastObs t - pastObs st)) :
    spend + nativePenalty I κ caps π u lam ω ≤ nativePenalty I κ caps π st lam ω := by
  have E : runFrom I κ caps π st ω (k+l) = u := by rw [native_run_add,hk,hl]
  have H := native_penalty_at_cut I κ caps π st ω (k+l) lam
  rw [E] at H
  have he := pastObs_le_run I κ caps π t ω l
  rw [hl] at he
  rw [hc]
  exact (add_le_add (ENNReal.ofReal_le_ofReal (sub_le_sub_right he _)) (le_refl _)).trans H

theorem probeNext_correct {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I)
    (R : Finset (Fin q)) (hs : IsHealthyEntry I st i.val R) (lam : ℝ) (ω : Sample I) :
    let a := ω i
    let rule := stageLocalRule caps π i st
    let exit := probeNext κ caps π i st a
    (∀ t, exit = some t →
      if decisionOf rule a.2 = some a.1 then IsHealthyEntry I t (i.val+1) R
      else ∃ r ∈ I.S i ∩ R, IsHealthyEntry I t (i.val+1) (R.erase r)) ∧
    localReviewSpend I i rule a + continuationPenalty I κ caps π lam exit ω ≤
      nativePenalty I κ caps π st lam ω := by
  let rule := stageLocalRule caps π i st
  let spend := localReviewSpend I i rule (ω i)
  have hspend : spend ≤ obsBillFrom I κ caps π st ω :=
    local_probe_spend_covered κ caps π i st ω hs
  have failPay (hfail : ¬ SuccessFrom I κ caps π st ω) :
      spend + continuationPenalty I κ caps π lam none ω ≤ nativePenalty I κ caps π st lam ω := by
    simp only [continuationPenalty,nativePenalty,if_neg hfail,mul_one]
    exact add_le_add hspend (le_refl _)
  dsimp only
  by_cases h : ∃ n, (stageLocalRule caps π i st (tapePrefix (ω i).2 n)).isSome
  · obtain ⟨t,k,ht,hk,hstage,hphase,hcost,hdrain,hstop⟩ :=
      probe_terminal_state κ caps π i st ω hs h
    cases status : probeStatus caps π i t with
    | more => exact (hstop status).elim
    | abandoned =>
      have he : probeNext κ caps π i st (ω i) = none := by
        simp only [probeNext,dif_pos h,ht,status]
      rw [he]
      refine ⟨by simp,failPay ?_⟩
      have fail := probe_abandoned_fails κ caps π i t ω hstage hphase hdrain status
      have E := native_success_at_cut I κ caps π st ω k
      rw [hk] at E
      exact fun q => fail (E.mp q)
    | checked b =>
      let v := writeAfterProbe i t b (ω i).1
      have hStep := writeAfterProbe_eq_step κ caps π i t ω b hstage status
      have hv : runFrom I κ caps π st ω (k+1) = v := by rw [runFrom,hk,hStep]
      have hvt : runFrom I κ caps π t ω 1 = v := hStep
      have hdecision : decisionOf (stageLocalRule caps π i st) (ω i).2 = some b := by
        rw [decisionOf,dif_pos h]
        change stageLocalRule caps π i st (tapePrefix (ω i).2 (Nat.find h)) = some b
        generalize hn : Nat.find h = n at ht ⊢
        unfold stageLocalRule
        rw [ht]
        simp [status]
      have ha := native_run_active_if_sameStage κ caps π i st t ω R k (healthy_active hs) hk hstage
      have failFrom (hf : ¬ SuccessFrom I κ caps π v ω) : ¬ SuccessFrom I κ caps π st ω := by
        have E := native_success_at_cut I κ caps π st ω (k+1)
        rw [hv] at E
        exact fun q => hf (E.mp q)
      by_cases good : b = (ω i).1
      · have he : probeNext κ caps π i st (ω i) = some v := by
          simp only [probeNext,dif_pos h,ht,status,if_pos good,v]
        rw [he]
        constructor
        · intro u e
          have e' := Option.some.inj e
          subst u
          have H := hdecision.trans (congrArg some good)
          rw [if_pos H]
          exact afterProbe_good caps π i t R b (ω i).1 ha status good
        · exact native_cost_after_exit κ caps π st t v ω k 1 lam spend hk hvt hcost
      · have ⟨badActive,badAlloc⟩ := afterProbe_bad i t R b (ω i).1 ha good
        have hE := firstExit_depends I κ caps π i v (fillStage i (ω i)) ω (fillStage_eq i (ω i))
        have he : probeNext κ caps π i st (ω i) = cleanExit i (firstExit I κ caps π i v ω) := by
          simp only [probeNext,dif_pos h,ht,status,if_neg good]
          change cleanExit i (firstExit I κ caps π i v (fillStage i (ω i))) = _
          rw [hE]
        rw [he]
        cases hx : firstExit I κ caps π i v ω with
        | none =>
          simp only [cleanExit]
          exact ⟨by simp,failPay (failFrom (firstExit_none_fails I κ caps π i v ω hx))⟩
        | some u =>
          by_cases hperm : PermanentError u i
          · simp only [cleanExit,if_pos hperm]
            refine ⟨by simp,failPay (failFrom ?_)⟩
            obtain ⟨l,hl,_,_⟩ := firstExit_witness I κ caps π i v ω u hx
            have E := native_success_at_cut I κ caps π v ω l
            rw [hl] at E
            exact fun q => hperm.fails κ caps ω π (E.mp q)
          · simp only [cleanExit,if_neg hperm]
            obtain ⟨l,hl,hchild⟩ := native_allocating_exit κ caps π i v u ω R badActive badAlloc hx
            constructor
            · intro z hz
              have e' := Option.some.inj hz
              subst z
              have H : decisionOf (stageLocalRule caps π i st) (ω i).2 ≠ some (ω i).1 := by
                rw [show decisionOf (stageLocalRule caps π i st) (ω i).2 = some b from hdecision]
                exact fun e => good (Option.some.inj e)
              rw [if_neg H]
              exact hchild.resolve_right hperm
            · have H : runFrom I κ caps π t ω (1+l) = u := by rw [native_run_add,hvt,hl]
              exact native_cost_after_exit κ caps π st t u ω k (1+l) lam spend hk H hcost
  · have he : probeNext κ caps π i st (ω i) = none := by simp only [probeNext,dif_neg h]
    rw [he]
    refine ⟨by simp,?_⟩
    have Htop : spend = ⊤ := by
      unfold spend localReviewSpend stopTime
      rw [dif_neg h, ENat.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (I.c_pos i)).ne']
    change spend + ENNReal.ofReal lam ≤ _
    rw [Htop,top_add]
    exact (by simpa only [Htop] using hspend : ⊤ ≤ obsBillFrom I κ caps π st ω).trans
      (le_self_add)

noncomputable def extractStageReduction {I : Instance N q} (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (i : Fin N) (st : State I)
    (R : Finset (Fin q)) (hs : IsHealthyEntry I st i.val R) (lam : ℝ) :
    StageReduction I κ caps π st i R lam where
  rule := stageLocalRule caps π i st
  next := probeNext κ caps π i st
  exit := by
    intro a t h
    have H := (probeNext_correct κ caps π i st R hs lam (fillStage i a)).1
    rw [fillStage_eq] at H
    exact H t h
  pointwise := fun ω => (probeNext_correct κ caps π i st R hs lam ω).2

end NativeLowerPK
end CausalFailureRank

end

section

namespace CausalFailureRank.NativeLowerPK

variable {N q : ℕ}

open MeasureTheory
open scoped ENNReal Classical in
theorem exact_lower_bridge (I : Instance N q) (κ : Contract) (caps : Caps N) (π : History I → Action N q)
    (st : State I) (i : ℕ) (R : Finset (Fin q)) (hst : IsHealthyEntry I st i R) (lam : ℝ)
    (hlam : 0 < lam) :
    ENNReal.ofReal (G I i R lam) ≤
      ∫⁻ ω, obsBillFrom I κ caps π st ω +
          ENNReal.ofReal lam * (if SuccessFrom I κ caps π st ω then 0 else 1) ∂(tapeLaw I) := by
  exact native_lower_induct I κ caps π lam hlam.le
    (fun j t U ht => ⟨extractStageReduction κ caps π j t U ht lam⟩) i st R hst

end CausalFailureRank.NativeLowerPK

end
section

open MeasureTheory
open scoped ENNReal Classical

namespace CausalFailureRank.NativeLowerPK
variable {N q : ℕ}

theorem init_isHealthy (I : Instance N q) :
    IsHealthyEntry I (initState I) 0 Finset.univ := by
  simp [IsHealthyEntry,initState]

theorem exact_lower_bound (I : Instance N q) (κ : Contract) (caps : Caps N) (p : Policy I) (δ : ℝ) (hδ : 0 < δ)
    (hsafe : failProb I κ caps p ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (G I 0 Finset.univ (1 / δ) - 1) ≤ expBill I κ caps p := by
  let st := initState I
  let lam := 1 / δ
  let μ := p.ν.prod (tapeLaw I)
  let g (x : p.Ω × Sample I) := obsBillFrom I κ caps (p.act x.1) st x.2
  let bad : Set (p.Ω × Sample I) := {x | ¬ SuccessFrom I κ caps (p.act x.1) st x.2}
  let cost := fun x : p.Ω × Sample I => nativePenalty I κ caps (p.act x.1) st lam x.2
  have actM (h : History I) : Measurable (fun x : p.Ω × Sample I => p.act x.1 h) :=
    (measurable_to_countable' (p.measurable_act h)).comp measurable_fst
  have hM : Measurable cost :=
    measurable_native_penalty I κ caps Prod.snd measurable_snd (fun x => p.act x.1) actM st lam
  have hg : Measurable g :=
    measurable_native_obsBill I κ caps Prod.snd measurable_snd (fun x => p.act x.1) actM st
  have hb : MeasurableSet bad :=
    (measurableSet_native_success I κ caps Prod.snd measurable_snd (fun x => p.act x.1) actM st).compl
  have H (s : p.Ω) : ENNReal.ofReal (G I 0 Finset.univ lam) ≤
      ∫⁻ ω, cost (s,ω) ∂(tapeLaw I) :=
    exact_lower_bridge I κ caps (p.act s) st 0 Finset.univ (init_isHealthy I) lam
      (one_div_pos.mpr hδ)
  have lower : ENNReal.ofReal (G I 0 Finset.univ lam) ≤ ∫⁻ x, cost x ∂μ := by
    change _ ≤ ∫⁻ x, cost x ∂(p.ν.prod (tapeLaw I))
    rw [lintegral_prod cost hM.aemeasurable]
    calc
      _ = ∫⁻ _ : p.Ω, ENNReal.ofReal (G I 0 Finset.univ lam) ∂p.ν := by simp
      _ ≤ _ := lintegral_mono H
  have splitCost : (∫⁻ x, cost x ∂μ) =
      (∫⁻ x, g x ∂μ) + ENNReal.ofReal lam * failProb I κ caps p := by
    have Hfun : cost = fun x => g x + bad.indicator (fun _ => ENNReal.ofReal lam) x := by
      funext x
      by_cases h : SuccessFrom I κ caps (p.act x.1) st x.2
      · have hb' : x ∉ bad := by simpa [bad] using h
        simp only [cost,nativePenalty,if_pos h,mul_zero,add_zero,g,Set.indicator_of_notMem hb']
      · have hb' : x ∈ bad := h
        simp only [cost,nativePenalty,if_neg h,mul_one,g,Set.indicator_of_mem hb']
    rw [Hfun,lintegral_add_left hg,lintegral_indicator_const hb]
    rfl
  have hSpend : (∫⁻ x, g x ∂μ) ≤ expBill I κ caps p :=
    lintegral_mono (fun x => obsBillFrom_le_billFrom I κ caps (p.act x.1) st x.2)
  have E : ENNReal.ofReal lam * ENNReal.ofReal δ = 1 := by
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hδ.le),one_div_mul_cancel hδ.ne',ENNReal.ofReal_one]
  rw [splitCost] at lower
  have H' : ENNReal.ofReal (G I 0 Finset.univ lam) ≤ expBill I κ caps p + 1 := lower.trans
    ((add_le_add hSpend (mul_le_mul_right hsafe _)).trans_eq (congrArg (expBill I κ caps p + ·) E))
  apply tsub_le_iff_right.mpr at H'
  rwa [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by norm_num)] at H'

end CausalFailureRank.NativeLowerPK

end
section
open MeasureTheory CausalFailureRank
open scoped ENNReal Classical
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (κ : Contract) (caps : Caps N) (p : Policy I) (δ : ℝ) (hδ : 0 < δ)
    (hsafe : failProb I κ caps p ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (G I 0 Finset.univ (1 / δ) - 1) ≤ expBill I κ caps p := by
  exact NativeLowerPK.exact_lower_bound I κ caps p δ hδ hsafe
end
