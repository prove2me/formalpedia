-- Prove2me | solution 1 for CausalFailureRank.reference_cost
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T16:20:19.850566+00:00
-- url     : https://prove2.me/submissions/d96fc7bb-a12f-4702-a202-b2d3fd8b4c1a

import Definitions.hex_80.hex_2c.Def_CausalFailureRank_coefficient
import Definitions.hex_64.hex_27.Def_CausalFailureRank_tapeLaw
import Definitions.hex_3b.hex_53.Def_CausalFailureRank_refController
import Definitions.hex_df.hex_bf.Def_CausalFailureRank_V
import Definitions.hex_4e.hex_13.Def_CausalFailureRank_J
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Definitions.hex_35.hex_10.Def_CausalFailureRank_Qanalytic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Asymptotics.Lemmas

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem obsAt_append (I : Instance N q) (i : Fin N) (h k : History I) :
    obsAt I i (h ++ k) = obsAt I i h ++ obsAt I i k := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp only [List.cons_append,obsAt] <;> try exact ih
    split <;> simp only [List.cons_append,ih]

theorem obsAt_none_of_old (I : Instance N q) (i : Fin N) (h : History I)
    (H : ∀ y : I.α i, Event.obs i y ∉ h) : obsAt I i h = [] := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have htail : ∀ y : I.α i, Event.obs i y ∉ h := by
      intro y hy
      exact H y (List.mem_cons_of_mem _ hy)
    cases e <;> simp only [obsAt]
    case obs j y =>
      split
      · rename_i hji
        subst j
        exact (H y (List.mem_cons_self ..)).elim
      · exact ih htail
    all_goals exact ih htail

theorem refMemory_append (I : Instance N q) (m : RefMemory q) (h k : History I) :
    (h ++ k).foldl (refUpdate I) m = k.foldl (refUpdate I) (h.foldl (refUpdate I) m) :=
  List.foldl_append

theorem refUpdate_stage_mono (I : Instance N q) (m : RefMemory q) (e : Event I) :
    m.stage ≤ (refUpdate I m e).stage := by
  cases e <;> simp only [refUpdate] <;> try omega <;> try exact le_rfl
  split <;> dsimp only <;> omega

theorem refFold_stage_mono (I : Instance N q) (m : RefMemory q) (h : History I) :
    m.stage ≤ (h.foldl (refUpdate I) m).stage := by
  induction h generalizing m with
  | nil => exact le_rfl
  | cons e h ih =>
    exact (refUpdate_stage_mono I m e).trans (ih (refUpdate I m e))

noncomputable def refActionCore (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (cap : Option (Fin N → ℕ))
    (m : RefMemory q) (h : History I) : Action N q :=
  if hi : m.stage < N then
    let i : Fin N := ⟨m.stage, hi⟩
    if m.awaiting then
      if db I i m.R = 0 then .stop
      else
        match sel i m.R with
        | some t => .commit t
        | none => .stop
    else if rank I i.val m.R = ⊤ then .write false
    else
      match sprtRule I i (target I i m.R m.r) (obsAt I i h) with
      | some b => .write b
      | none =>
          match cap with
          | some Q => if (obsAt I i h).length < Q i then .review else .stop
          | none => .review
  else .stop

theorem refAction_restart (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (cap : Option (Fin N → ℕ))
    (i₀ i : ℕ) (R₀ R : Finset (Fin q)) (r₀ r : ℝ) (h k : History I)
    (hm : h.foldl (refUpdate I) ⟨i₀,R₀,r₀,none,false⟩ = ⟨i,R,r,none,false⟩)
    (hold : ∀ j : Fin N, i ≤ j.val → obsAt I j h = []) :
    refAction I sel cap i₀ R₀ r₀ (h++k) = refAction I sel cap i R r k := by
  change refActionCore I sel cap ((h++k).foldl (refUpdate I) ⟨i₀,R₀,r₀,none,false⟩) (h++k) =
    refActionCore I sel cap (k.foldl (refUpdate I) ⟨i,R,r,none,false⟩) k
  rw [List.foldl_append,hm]
  let m := k.foldl (refUpdate I) ⟨i,R,r,none,false⟩
  have H : i ≤ m.stage := refFold_stage_mono I ⟨i,R,r,none,false⟩ k
  change refActionCore I sel cap m (h++k) = refActionCore I sel cap m k
  unfold refActionCore
  split
  next hi =>
    have hobs : obsAt I ⟨m.stage,hi⟩ (h++k) = obsAt I ⟨m.stage,hi⟩ k := by
      rw [obsAt_append,hold _ H,List.nil_append]
    simp only [hobs]
  next hi => rfl

end ReferenceCostPK
end CausalFailureRank

end
open CausalFailureRank.ReferenceCostPK

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem target_pos_le_quarter (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) :
    0 < target I i R r ∧ target I i R r ≤ 1/4 := by
  unfold target
  split
  · constructor <;> linarith
  · unfold pj
    refine ⟨by positivity,?_⟩
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith [show (0 : ℝ) ≤ B (db I i R).toNat r by positivity]

theorem reference_bad_risk_range (r p : ℝ) (hr : 0 < r) (hp : 0 < p) :
    0 < min (1/4) (r/(2*p)) ∧ min (1/4) (r/(2*p)) ≤ 1/4 :=
  ⟨lt_min (by norm_num) (div_pos hr (mul_pos (by norm_num) hp)),min_le_left _ _⟩

theorem reference_good_or_abort (r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e) (h : e ≤ r/2) :
    (1-e)*(r/2)+e ≤ r := by
  nlinarith [mul_nonneg he hr]

theorem reference_good_or_recover (r p e : ℝ) (hr : 0 ≤ r) (hp : 0 < p)
    (he : 0 ≤ e) (h : e ≤ p) :
    (1-e)*(r/2)+e*min (1/4) (r/(2*p)) ≤ r := by
  have hc : 0 ≤ min (1/4 : ℝ) (r/(2*p)) := le_min (by norm_num)
    (div_nonneg hr (mul_nonneg (by norm_num) hp.le))
  have H := mul_le_mul_of_nonneg_right h hc
  have H' := mul_le_mul_of_nonneg_left (min_le_right (1/4) (r/(2*p))) hp.le
  have E : p*(r/(2*p)) = r/2 := by field_simp [hp.ne']
  rw [E] at H'
  nlinarith [mul_nonneg he hr]

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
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

end ReferenceCostPK
end CausalFailureRank

end

section
open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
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

end ReferenceCostPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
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

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

def readOne {I : Instance N q} (i : Fin N) (t : State I) (y : I.α i) : State I :=
  { t with
    reviews := t.reviews+1
    calls := t.calls+1
    history := t.history ++ [.obs i y] }

theorem atStage_same {I : Instance N q} (t : State I) (i : Fin N)
    (h : t.stage = i.val) (f : Fin N → State I) :
    t.atStage f = f i := by
  unfold State.atStage
  rw [dif_pos (h ▸ i.isLt)]
  congr 1
  exact Fin.ext h

theorem tapePrefix_succ {I : Instance N q} {i : Fin N} (t : ℕ → I.α i) (n : ℕ) :
    tapePrefix t (n+1) = tapePrefix t n ++ [t n] := by
  simp [tapePrefix,List.range_succ,List.map_append]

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

end ReferenceCostPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

def initMemory (i : ℕ) (R : Finset (Fin q)) (r : ℝ) : RefMemory q :=
  ⟨i,R,r,none,false⟩

structure RefGoodEntry {I : Instance N q} (st : State I)
    (base : RefMemory q) (i : ℕ) (R : Finset (Fin q)) (r : ℝ) : Prop where
  stage : st.stage = i
  phase : st.phase = .reviewing
  reviews : st.reviews = 0
  unused : st.unused = R
  openRun : st.halted = false
  pending : ∀ j, st.pending j = none
  wrong : st.wrong = ∅
  memory : st.history.foldl (refUpdate I) base = initMemory i R r
  past : ∀ j : Fin N, i ≤ j.val → obsAt I j st.history = []

theorem reference_entry_is_good (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (r : ℝ) :
    RefGoodEntry (entryState I i R) (initMemory i R r) i R r := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,rfl,fun _ _ => rfl⟩

noncomputable def controllerTest (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (r : ℝ) (ys : List (I.α i)) : Option Bool :=
  if rank I i.val R = ⊤ then some false else sprtRule I i (target I i R r) ys

def reviewedState {I : Instance N q} (st : State I) (i : Fin N) (ys : List (I.α i)) : State I :=
  { st with reviews := ys.length
            calls := st.calls + ys.length
            history := st.history ++ ys.map (Event.obs i) }

theorem reviewedState_empty {I : Instance N q} (st : State I) (i : Fin N) (h : st.reviews = 0) :
    reviewedState st i [] = st := by
  cases st
  simp_all [reviewedState]

theorem reviewedState_push {I : Instance N q} (st : State I) (i : Fin N)
    (ys : List (I.α i)) (y : I.α i) :
    reviewedState st i (ys ++ [y]) = readOne i (reviewedState st i ys) y := by
  simp [reviewedState,readOne,List.append_assoc,Nat.add_assoc]

theorem obsAt_self_map (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    obsAt I i (ys.map (Event.obs i)) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simpa [obsAt,ih]

theorem obsAt_cross_map (I : Instance N q) (i j : Fin N) (h : i ≠ j) (ys : List (I.α i)) :
    obsAt I j (ys.map (Event.obs i)) = [] := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [obsAt,h,ih]

theorem refMemory_on_obs (I : Instance N q) (i : Fin N) (mem : RefMemory q) (ys : List (I.α i)) :
    (ys.map (Event.obs i)).foldl (refUpdate I) mem = mem := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact ih

theorem reviewedState_mem {I : Instance N q} (st : State I) (base : RefMemory q) (i : Fin N)
    (ys : List (I.α i)) :
    (reviewedState st i ys).history.foldl (refUpdate I) base =
      st.history.foldl (refUpdate I) base := by
  simp [reviewedState,List.foldl_append,refMemory_on_obs]

theorem reviewedState_obs {I : Instance N q} (st : State I) (base : RefMemory q) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st base i.val R r)
    (ys : List (I.α i)) : obsAt I i (reviewedState st i ys).history = ys := by
  rw [reviewedState,obsAt_append,h.past i le_rfl,obsAt_self_map,List.nil_append]

theorem reviewedState_no_future_obs {I : Instance N q} (st : State I) (base : RefMemory q) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st base i.val R r) (ys : List (I.α i))
    (j : Fin N) (hj : i.val < j.val) :
    obsAt I j (reviewedState st i ys).history = [] := by
  rw [reviewedState,obsAt_append,h.past j hj.le,obsAt_cross_map I i j (fun e => hj.ne (congrArg Fin.val e)),
    List.nil_append]

theorem refAction_on_reviewedState (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) :
    refAction I sel none i₀ R₀ r₀ (reviewedState st i ys).history =
      match controllerTest I i R r ys with
      | some b => .write b
      | none => .review := by
  change refActionCore I sel none
    ((reviewedState st i ys).history.foldl (refUpdate I) (initMemory i₀ R₀ r₀))
    (reviewedState st i ys).history = _
  rw [reviewedState_mem,h.memory]
  unfold refActionCore
  simp only [initMemory, Fin.isLt,dif_pos,Bool.false_eq_true,if_false]
  have H := reviewedState_obs st (initMemory i₀ R₀ r₀) i R r h ys
  simp only [H,controllerTest]
  split <;> rfl

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem ref_review_run (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ω : Sample I) (n : ℕ)
    (hn : ∀ k < n, controllerTest I i R r (tapePrefix (ω i).2 k) = none) :
    runFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω n =
       reviewedState st i (tapePrefix (ω i).2 n) := by
  induction n with
  | zero => exact (reviewedState_empty st i h.reviews).symm
  | succ n ih =>
    let ys := tapePrefix (ω i).2 n
    let u := reviewedState st i ys
    have H := ih fun k hk => hn k (Nat.lt_succ_of_lt hk)
    have H' := refAction_on_reviewedState I sel i₀ R₀ r₀ st i R r h ys
    rw [hn n (Nat.lt_succ_self n)] at H'
    change refAction I sel none i₀ R₀ r₀ u.history = .review at H'
    rw [runFrom,H]
    change step I .currentPay (noCaps N) ω u
      (refAction I sel none i₀ R₀ r₀ u.history) = _
    rw [H',step,if_neg (show ¬u.halted = true by simp [u,reviewedState,h.openRun])]
    rw [atStage_same u i h.stage]
    have hu : u.reviews = n := by simp [u,reviewedState,ys,tapePrefix]
    have he : u.phase = .reviewing ∧ (u.reviews : ℕ∞) < (noCaps N).Q i ∧
        ((u.calls+1 : ℕ) : ℕ∞) ≤ (noCaps N).H := by
      exact ⟨h.phase, by simp [noCaps], by simp [noCaps]⟩
    rw [if_pos he,tapePrefix_succ,reviewedState_push]
    change readOne i u ((ω i).2 u.reviews) = readOne i u ((ω i).2 n)
    rw [hu]

noncomputable def goodChildRisk (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ) :
    ℝ := if rank I i.val R = ⊤ then r else r/2

noncomputable def badChildRisk (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ) :
    ℝ := if rank I i.val R = ⊤ then r else min (1/4) (r/(2*target I i R r))

def writtenReport {I : Instance N q} (i : Fin N) (u : State I) (b x : Bool) : State I :=
  {u with calls := u.calls + I.normalCalls i
          history := u.history ++ [Event.wrote i b,Event.report i x] }

def wrongWritten {I : Instance N q} (i : Fin N) (u : State I) (b x : Bool) : State I :=
  {writtenReport i u b x with phase := .allocating, wrong := insert i u.wrong}

def commitPaid {I : Instance N q} (i : Fin N) (u : State I) (j : Fin q) : State I :=
  {u with
   unused := u.unused.erase j
   calls := u.calls+1
   wrong := u.wrong.erase i
   history := u.history ++ [Event.committed i j,Event.executed i j]}.advance

theorem reviewed_write_step (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b : Bool)
    (hb : controllerTest I i R r ys = some b) :
    let u := reviewedState st i ys
    step I .currentPay (noCaps N) ω u (refAction I sel none i₀ R₀ r₀ u.history) =
      if b = (ω i).1 then (writtenReport i u b (ω i).1).advance
      else wrongWritten i u b (ω i).1 := by
  let u := reviewedState st i ys
  have H := refAction_on_reviewedState I sel i₀ R₀ r₀ st i R r h ys
  rw [hb] at H
  dsimp only at H
  change step I .currentPay (noCaps N) ω u (refAction I sel none i₀ R₀ r₀ u.history) = _
  rw [H,step,if_neg (show ¬u.halted = true by simp [u,reviewedState,h.openRun])]
  dsimp only
  rw [atStage_same u i h.stage, if_pos (show u.phase = .reviewing ∧
    ((u.calls + I.normalCalls i : ℕ) : ℕ∞) ≤ (noCaps N).H from ⟨h.phase,by simp [noCaps]⟩)]
  rfl

theorem reviewed_correct_entry (I : Instance N q)
    (st : State I) (base : RefMemory q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st base i.val R r) (ys : List (I.α i)) (b : Bool) :
    RefGoodEntry (writtenReport i (reviewedState st i ys) b b).advance
        base (i.val+1) R (goodChildRisk I i R r) := by
  let u := reviewedState st i ys
  refine ⟨by simp [u,writtenReport,State.advance,reviewedState,h.stage],rfl,rfl,h.unused,
    h.openRun,h.pending,h.wrong,?_,?_⟩
  · change (u.history ++ [Event.wrote i b,Event.report i b]).foldl (refUpdate I) base = _
    rw [List.foldl_append,reviewedState_mem,h.memory]
    simp [refUpdate,initMemory,goodChildRisk]
  · intro j hj
    change obsAt I j (u.history ++ [Event.wrote i b,Event.report i b]) = []
    rw [obsAt_append,reviewedState_no_future_obs st base i R r h ys j (by omega)]
    rfl

theorem wrongWritten_memory (I : Instance N q)
    (st : State I) (base : RefMemory q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st base i.val R r) (ys : List (I.α i)) (b x : Bool) (hw : b ≠ x) :
    (wrongWritten i (reviewedState st i ys) b x).history.foldl (refUpdate I) base =
      ⟨i.val,R,r,some b,true⟩ := by
  change ((reviewedState st i ys).history ++ [Event.wrote i b,Event.report i x]).foldl (refUpdate I) base = _
  rw [List.foldl_append,reviewedState_mem,h.memory]
  simp [refUpdate,initMemory,hw]

theorem reviewed_commit_entry (I : Instance N q)
    (st : State I) (base : RefMemory q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st base i.val R r) (ys : List (I.α i)) (b x : Bool) (hw : b ≠ x)
    (j : Fin q) :
    RefGoodEntry (commitPaid i (wrongWritten i (reviewedState st i ys) b x) j)
        base (i.val+1) (R.erase j) (badChildRisk I i R r) := by
  let v := wrongWritten i (reviewedState st i ys) b x
  refine ⟨by simp [commitPaid,State.advance,v,wrongWritten,writtenReport,reviewedState,h.stage],
    rfl,rfl,by change st.unused.erase j = R.erase j; rw [h.unused],h.openRun,h.pending,?_,?_,?_⟩
  · simp [commitPaid,State.advance,v,wrongWritten,writtenReport,reviewedState,h.wrong]
  · change (v.history ++ [Event.committed i j,Event.executed i j]).foldl (refUpdate I) base = _
    rw [List.foldl_append,wrongWritten_memory I st base i R r h ys b x hw]
    simp [refUpdate,initMemory,badChildRisk]
  · intro l hl
    change obsAt I l (((reviewedState st i ys).history ++ [Event.wrote i b,Event.report i x]) ++
      [Event.committed i j,Event.executed i j]) = []
    have E := reviewedState_no_future_obs st base i R r h ys l (by omega)
    simp [obsAt_append,obsAt,E]

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem db_nonzero_has_tool (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (h : db I i R ≠ 0) : (I.S i ∩ R).Nonempty := by
  by_contra hn
  have E := Finset.not_nonempty_iff_eq_empty.mp hn
  apply h
  simp [db,gameBadRank,E]

theorem refAction_on_wrongWritten (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (b x : Bool) (hw : b ≠ x) :
    refAction I sel none i₀ R₀ r₀ (wrongWritten i (reviewedState st i ys) b x).history =
    if db I i R = 0 then .stop else
      match sel i R with
      | some j => .commit j
      | none => .stop := by
  change refActionCore I sel none
    ((wrongWritten i (reviewedState st i ys) b x).history.foldl (refUpdate I) (initMemory i₀ R₀ r₀)) _ = _
  rw [wrongWritten_memory I st _ i R r h ys b x hw]
  unfold refActionCore
  simp only [Fin.isLt,dif_pos,if_true] <;> rfl

theorem ref_wrong_commit_step (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b x : Bool) (hw : b ≠ x)
    (j : Fin q) (hd : db I i R ≠ 0) (hj : sel i R = some j) (hcompat : j ∈ I.S i ∩ R) :
    let v := wrongWritten i (reviewedState st i ys) b x
    step I .currentPay (noCaps N) ω v (refAction I sel none i₀ R₀ r₀ v.history) = commitPaid i v j := by
  let v := wrongWritten i (reviewedState st i ys) b x
  have HA := refAction_on_wrongWritten I sel i₀ R₀ r₀ st i R r h ys b x hw
  rw [if_neg hd,hj] at HA
  change step I .currentPay (noCaps N) ω v (refAction I sel none i₀ R₀ r₀ v.history) = _
  rw [show refAction I sel none i₀ R₀ r₀ v.history = .commit j from HA]
  unfold step
  rw [if_neg (show ¬ v.halted = true by simp [v,wrongWritten,writtenReport,reviewedState,h.openRun])]
  dsimp only
  rw [atStage_same v i h.stage]
  obtain ⟨hit,hR⟩ := Finset.mem_inter.mp hcompat
  have HE : v.phase = .allocating ∧ j ∈ I.S i ∧ j ∈ v.unused :=
    ⟨rfl,hit,by change j ∈ st.unused; rwa [h.unused]⟩
  rw [if_pos HE]
  have HT : ((v.calls+1 : ℕ) : ℕ∞) ≤ (noCaps N).H := by simp [noCaps]
  rw [if_pos HT]
  simp [commitPaid,List.append_assoc]
  rfl

theorem ref_wrong_abort_fails (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b x : Bool) (hw : b ≠ x)
    (hd : db I i R = 0) :
    ¬ SuccessFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀)
      (wrongWritten i (reviewedState st i ys) b x) ω := by
  let v := wrongWritten i (reviewedState st i ys) b x
  have HA := refAction_on_wrongWritten I sel i₀ R₀ r₀ st i R r h ys b x hw
  rw [if_pos hd] at HA
  have H (a) : runFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) v ω a =
      if a = 0 then v else v.halt := by
    cases a with
    | zero => rfl
    | succ k =>
      have H₁ : runFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) v ω 1 = v.halt := by
        simp only [runFrom,show refAction I sel none i₀ R₀ r₀ v.history = .stop from HA,
          step,if_neg (show ¬ v.halted = true by simp [v,wrongWritten,writtenReport,reviewedState,h.openRun])]
      rw [show k+1 = 1+k by omega,native_run_add,H₁,native_run_halted_absorbs _ _ _ _ _ _ rfl]
      simp
  rintro ⟨k,hk,_⟩
  change _ = N at hk
  rw [H k] at hk
  have E : v.stage = i.val := h.stage
  split at hk <;> exact (Nat.ne_of_lt i.isLt) (E.symm.trans hk)

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

noncomputable def localChoice {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    Option (ℕ × Bool) :=
  if h : ∃ n, (rule (tapePrefix tape n)).isSome then
    (rule (tapePrefix tape (Nat.find h))).map (fun b => (Nat.find h,b)) else none

theorem localChoice_none {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (h : localChoice rule tape = none) (k : ℕ) : rule (tapePrefix tape k) = none := by
  by_contra hn
  have E : ∃ n, (rule (tapePrefix tape n)).isSome := ⟨k,Option.isSome_iff_ne_none.mpr hn⟩
  have H := Nat.find_spec E
  unfold localChoice at h
  rw [dif_pos E] at h
  cases ha : rule (tapePrefix tape (Nat.find E)) <;> simp [ha] at h H

theorem localChoice_some {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (n : ℕ) (b : Bool) (h : localChoice rule tape = some (n,b)) :
    rule (tapePrefix tape n) = some b ∧ ∀ k < n, rule (tapePrefix tape k) = none := by
  unfold localChoice at h
  split at h
  next E =>
    cases ha : rule (tapePrefix tape (Nat.find E)) with
    | none => simp [ha] at h
    | some b' =>
      have he : (Nat.find E,b') = (n,b) := Option.some.inj (by simpa only [ha,Option.map_some] using h)
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change Nat.find E = n at h₁
      change b' = b at h₂
      refine ⟨by rw [← h₁,ha,h₂],?_⟩
      intro k hk
      have hn := Nat.find_min E (show k < Nat.find E from h₁ ▸ hk)
      cases h' : rule (tapePrefix tape k)
      · rfl
      · exact (hn (by simp [h'])).elim
  next E => simp at h

theorem localChoice_snd {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    (localChoice rule tape).map Prod.snd = decisionOf rule tape := by
  unfold localChoice decisionOf
  split
  next E =>
    cases rule (tapePrefix tape (Nat.find E)) <;> rfl
  next E => rfl

theorem localChoice_some_always_false {α : Type} (tape : ℕ → α) :
    localChoice (fun _ => some false) tape = some (0,false) := by
  have E : ∃ n, ((fun _ : List α => some false) (tapePrefix tape n)).isSome := ⟨0,rfl⟩
  unfold localChoice
  rw [dif_pos E]
  have H : Nat.find E = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' E (by rfl))
  rw [H]
  rfl

inductive RefCut (I : Instance N q)
  | stuck
  | abort
  | good (state : State I)
  | bad (tool : Fin q) (state : State I)

noncomputable def referenceCut (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i : Fin N) (R : Finset (Fin q)) (r : ℝ) (st : State I)
    (a : Bool × (ℕ → I.α i)) : RefCut I :=
  match localChoice (controllerTest I i R r) a.2 with
  | none => .stuck
  | some (n,b) =>
    let u := reviewedState st i (tapePrefix a.2 n)
    if b = a.1 then .good (writtenReport i u b a.1).advance
    else if db I i R = 0 then .abort
    else
      match sel i R with
      | none => .abort
      | some j => .bad j (commitPaid i (wrongWritten i u b a.1) j)

-- The selected post-stage state is an actual point of the native run.
theorem referenceCut_sound (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ω : Sample I) :
    let π := refAction I sel none i₀ R₀ r₀
    match referenceCut I sel i R r st (ω i) with
    | .stuck | .abort => ¬ SuccessFrom I .currentPay (noCaps N) π st ω
    | .good t => RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) ∧
        ∃ n, runFrom I .currentPay (noCaps N) π st ω n = t
    | .bad j t => j ∈ I.S i ∩ R ∧ rank I (i.val+1) (R.erase j) = db I i R ∧
        RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) ∧
        ∃ n, runFrom I .currentPay (noCaps N) π st ω n = t := by
  let π := refAction I sel none i₀ R₀ r₀
  let rule := controllerTest I i R r
  unfold referenceCut
  cases H : localChoice rule (ω i).2 with
  | none =>
    dsimp only
    rintro ⟨n,hs,_⟩
    have Hrun := ref_review_run I sel i₀ R₀ r₀ st i R r h ω n
      (fun k _ => localChoice_none rule (ω i).2 H k)
    rw [Hrun] at hs
    exact (Nat.ne_of_lt i.isLt) (h.stage.symm.trans hs)
  | some nb =>
    obtain ⟨n,b⟩ := nb
    dsimp only
    let ys := tapePrefix (ω i).2 n
    let u := reviewedState st i ys
    let v := wrongWritten i u b (ω i).1
    obtain ⟨hb,hprefix⟩ := localChoice_some rule (ω i).2 n b H
    have Hrun := ref_review_run I sel i₀ R₀ r₀ st i R r h ω n hprefix
    have Hstep := reviewed_write_step I sel i₀ R₀ r₀ st i R r h ys ω b hb
    by_cases hw : b = (ω i).1
    · rw [if_pos hw]
      have hcut : runFrom I .currentPay (noCaps N) π st ω (n+1) =
          (writtenReport i u b (ω i).1).advance := by
        rw [runFrom,Hrun]
        exact Hstep.trans (if_pos hw)
      exact ⟨hw ▸ reviewed_correct_entry I st _ i R r h ys b,⟨n+1,hcut⟩⟩
    · rw [if_neg hw]
      have hcut : runFrom I .currentPay (noCaps N) π st ω (n+1) = v := by
        rw [runFrom,Hrun]
        exact Hstep.trans (if_neg hw)
      by_cases hd : db I i R = 0
      · rw [if_pos hd]
        have fail := ref_wrong_abort_fails I sel i₀ R₀ r₀ st i R r h ys ω b (ω i).1 hw hd
        have E := native_success_at_cut I .currentPay (noCaps N) π st ω (n+1)
        rw [hcut] at E
        exact fun e => fail (E.mp e)
      · rw [if_neg hd]
        obtain ⟨j,hj,hcompat,hRank⟩ := hsel i R (db_nonzero_has_tool I i R hd)
        rw [hj]
        have Hc := ref_wrong_commit_step I sel i₀ R₀ r₀ st i R r h ys ω b (ω i).1 hw j hd hj hcompat
        refine ⟨hcompat,hRank,reviewed_commit_entry I st _ i R r h ys b (ω i).1 hw j,⟨n+1+1,?_⟩⟩
        rw [runFrom,hcut]
        exact Hc

end ReferenceCostPK
end CausalFailureRank

end

section
open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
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

end ReferenceCostPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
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

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem native_obsBill_at_cut_le (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    obsBillFrom I κ caps π st ω ≤
      ENNReal.ofReal (pastObs (runFrom I κ caps π st ω k) - pastObs st) +
      obsBillFrom I κ caps π (runFrom I κ caps π st ω k) ω := by
  let t := runFrom I κ caps π st ω k
  change (⨆ n, ENNReal.ofReal (pastObs (runFrom I κ caps π st ω n) - pastObs st)) ≤
    ENNReal.ofReal (pastObs t - pastObs st) + obsBillFrom I κ caps π t ω
  apply iSup_le
  intro n
  by_cases hn : k ≤ n
  · have E : n = k + (n-k) := by omega
    rw [E,native_run_add]
    change ENNReal.ofReal (pastObs (runFrom I κ caps π t ω (n-k)) - pastObs st) ≤ _
    have H₁ : 0 ≤ pastObs t - pastObs st := sub_nonneg.mpr (pastObs_le_run I κ caps π st ω k)
    have H₂ : 0 ≤ pastObs (runFrom I κ caps π t ω (n-k)) - pastObs t :=
      sub_nonneg.mpr (pastObs_le_run I κ caps π t ω (n-k))
    have L : ENNReal.ofReal (pastObs (runFrom I κ caps π t ω (n-k)) - pastObs t) ≤
        obsBillFrom I κ caps π t ω :=
      le_iSup (fun k => ENNReal.ofReal (pastObs (runFrom I κ caps π t ω k) - pastObs t)) (n-k)
    rw [show pastObs (runFrom I κ caps π t ω (n-k)) - pastObs st =
        (pastObs t - pastObs st) + (pastObs (runFrom I κ caps π t ω (n-k)) - pastObs t) by ring,
      ENNReal.ofReal_add H₁ H₂]
    exact add_le_add (le_refl _) L
  · have hnk := le_of_lt (lt_of_not_ge hn)
    have H := pastObs_le_run I κ caps π (runFrom I κ caps π st ω n) ω (k-n)
    rw [← native_run_add,Nat.add_sub_of_le hnk] at H
    exact (ENNReal.ofReal_le_ofReal (sub_le_sub_right H _)).trans le_self_add

theorem reviewedState_obsCost {I : Instance N q} (st : State I) (i : Fin N)
    (ys : List (I.α i)) :
    pastObs (reviewedState st i ys) = pastObs st + (ys.length : ℝ) * I.c i := by
  unfold pastObs reviewedState
  simp only [List.map_append,List.sum_append]
  congr 1
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,Event.obsCharge,List.length_cons,Nat.cast_succ]
    rw [ih]
    ring

theorem localChoice_stopTime {α : Type} (rule : List α → Option Bool) (t : ℕ → α) (n : ℕ)
    (b : Bool) (h : localChoice rule t = some (n,b)) : stopTime rule t = n := by
  unfold localChoice at h
  unfold stopTime
  split at h
  next E =>
    rw [dif_pos E]
    cases e : rule (tapePrefix t (Nat.find E)) with
    | none => simp [e] at h
    | some b' =>
      have he : (Nat.find E,b') = (n,b) :=
        Option.some.inj (by simpa only [e,Option.map_some] using h)
      have hh := congrArg Prod.fst he
      change Nat.find E = n at hh
      rw [hh]
  next E => simp at h

noncomputable def refTestBill (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (a : Bool × (ℕ → I.α i)) : ℝ≥0∞ :=
    ENNReal.ofReal (I.c i) * (stopTime (controllerTest I i R r) a.2 : ℝ≥0∞)

theorem refTestBill_at_choice (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (a : Bool × (ℕ → I.α i)) (n : ℕ) (b : Bool) (h : localChoice (controllerTest I i R r) a.2 = some (n,b))
    (st : State I) :
    refTestBill I i R r a = ENNReal.ofReal (pastObs (reviewedState st i (tapePrefix a.2 n)) - pastObs st) := by
  unfold refTestBill
  rw [localChoice_stopTime _ _ n b h,reviewedState_obsCost,add_sub_cancel_left]
  simp [tapePrefix,ENNReal.ofReal_mul (show 0 ≤ ((n : ℕ) : ℝ) by positivity),mul_comm]

theorem refTestBill_stuck (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (a : Bool × (ℕ → I.α i)) (h : localChoice (controllerTest I i R r) a.2 = none) :
    refTestBill I i R r a = ⊤ := by
  have E : ¬∃ n, (controllerTest I i R r (tapePrefix a.2 n)).isSome := by
    rintro ⟨n,hn⟩
    rw [localChoice_none _ _ h n] at hn
    contradiction
  unfold refTestBill stopTime
  rw [dif_neg E,ENat.toENNReal_top,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (I.c_pos i)).ne']

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

noncomputable def refCutObsBill (I : Instance N q)
    (π : History I → Action N q) : RefCut I → Sample I → ℝ≥0∞
  | .good s | .bad _ s => obsBillFrom I .currentPay (noCaps N) π s
  | .stuck | .abort => fun _ => 0

theorem obsBillFrom_stop_eq_zero (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I)
    (h : π st.history = .stop) :
    obsBillFrom I κ caps π st ω = 0 := by
  have H (n : ℕ) : pastObs (runFrom I κ caps π st ω n) = pastObs st := by
    cases n with
    | zero => rfl
    | succ n =>
      by_cases hh : st.halted = true
      · rw [native_run_halted_absorbs κ caps ω π st _ hh]
      · have E : runFrom I κ caps π st ω 1 = st.halt := by
          simp only [runFrom,h,step,if_neg hh]
        rw [show n+1 = 1+n by omega,native_run_add,E,native_run_halted_absorbs κ caps ω π _ _ rfl]
        rfl
  change (⨆ n, ENNReal.ofReal (pastObs (runFrom I κ caps π st ω n) - pastObs st)) = 0
  simp only [H,sub_self,ENNReal.ofReal_zero,iSup_const]

theorem reference_observation_cut (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (st : State I) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r) (ω : Sample I) :
    let π := refAction I sel none i₀ R₀ r₀
    obsBillFrom I .currentPay (noCaps N) π st ω ≤
      refTestBill I i R r (ω i) + refCutObsBill I π (referenceCut I sel i R r st (ω i)) ω := by
  let π := refAction I sel none i₀ R₀ r₀
  let a := ω i
  cases hchoice : localChoice (controllerTest I i R r) a.2 with
  | none =>
    have H := refTestBill_stuck I i R r a hchoice
    change _ ≤ refTestBill I i R r a + _
    rw [H, top_add]
    exact le_top
  | some nb =>
    obtain ⟨n,b⟩ := nb
    have H := refTestBill_at_choice I i R r a n b hchoice st
    let ys := tapePrefix a.2 n
    let u := reviewedState st i ys
    let x := a.1
    let v := wrongWritten i u b x
    have hcut : referenceCut I sel i R r st a =
        if b = x then .good (writtenReport i u b x).advance
        else if db I i R = 0 then .abort else
          match sel i R with
          | none => .abort
          | some j => .bad j (commitPaid i v j) := by
      unfold referenceCut
      rw [hchoice] <;> rfl
    change _ ≤ refTestBill I i R r a + refCutObsBill I π (referenceCut I sel i R r st a) ω
    rw [H,hcut]
    have K := referenceCut_sound I sel hsel i₀ R₀ r₀ st i R r h ω
    dsimp only at K
    have hc : referenceCut I sel i R r st (ω i) = referenceCut I sel i R r st a := rfl
    rw [hc,hcut] at K
    by_cases hw : b = x
    · simp only [if_pos hw] at K ⊢
      obtain ⟨_,m,hm⟩ := K
      have B := native_obsBill_at_cut_le I .currentPay (noCaps N) π st ω m
      rw [hm] at B
      change _ ≤ ENNReal.ofReal (pastObs u - pastObs st) +
        obsBillFrom I .currentPay (noCaps N) π (writtenReport i u b x).advance ω
      simpa [writtenReport,State.advance,pastObs,List.map_append,List.sum_append,Event.obsCharge] using B
    · simp only [if_neg hw] at K ⊢
      by_cases hd : db I i R = 0
      · rw [if_pos hd]
        obtain ⟨hstep,hprefix⟩ := localChoice_some (controllerTest I i R r) a.2 n b hchoice
        have hN := ref_review_run I sel i₀ R₀ r₀ st i R r h ω n hprefix
        have hW := reviewed_write_step I sel i₀ R₀ r₀ st i R r h ys ω b hstep
        have hx : runFrom I .currentPay (noCaps N) π st ω (n+1) = v := by
          rw [runFrom,hN]
          exact hW.trans (if_neg hw)
        have hA := refAction_on_wrongWritten I sel i₀ R₀ r₀ st i R r h ys b x hw
        rw [if_pos hd] at hA
        have S : obsBillFrom I .currentPay (noCaps N) π v ω = 0 :=
          obsBillFrom_stop_eq_zero I .currentPay (noCaps N) π v ω hA
        have B := native_obsBill_at_cut_le I .currentPay (noCaps N) π st ω (n+1)
        rw [hx,S] at B
        change _ ≤ ENNReal.ofReal (pastObs u - pastObs st) + 0
        simpa [v,wrongWritten,writtenReport,pastObs,List.map_append,List.sum_append,Event.obsCharge] using B
      · obtain ⟨j,hj,_,_⟩ := hsel i R (db_nonzero_has_tool I i R hd)
        simp only [if_neg hd,hj] at K ⊢
        obtain ⟨_,_,_,m,hm⟩ := K
        have B := native_obsBill_at_cut_le I .currentPay (noCaps N) π st ω m
        rw [hm] at B
        change _ ≤ ENNReal.ofReal (pastObs u - pastObs st) +
          obsBillFrom I .currentPay (noCaps N) π (commitPaid i v j) ω
        simpa [v,commitPaid,wrongWritten,writtenReport,State.advance,pastObs,List.map_append,
          List.sum_append,Event.obsCharge] using B

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK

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

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK

theorem lintegral_oneCoordinate_continuation_upper_succ
    {n : ℕ} {X : Fin (n+1) → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin (n+1)) {S : Type*}
    (total : (∀ j, X j) → ℝ≥0∞) (spent lower : X i → ℝ≥0∞)
    (next : X i → S) (cont : S → (∀ j, X j) → ℝ≥0∞)
    (htotal : Measurable total) (hcont : ∀ s, Measurable (cont s))
    (hindep : ∀ s x y, (∀ j, j ≠ i → x j = y j) → cont s x = cont s y)
    (hpoint : ∀ x, total x ≤ spent (x i) + cont (next (x i)) x)
    (hbound : ∀ a, (∫⁻ x, cont (next a) x ∂(Measure.pi μ)) ≤ lower a) :
    (∫⁻ x, total x ∂(Measure.pi μ)) ≤ ∫⁻ a, spent a + lower a ∂(μ i) := by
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
  rw [lintegral_prod (fun z => total (e.symm z)) (htotal.comp e.symm.measurable).aemeasurable]
  apply lintegral_mono
  intro a
  calc
    _ ≤ ∫⁻ v, spent a + cont (next a) (e.symm (a,v)) ∂ν := by
      apply lintegral_mono
      intro v
      simpa only [at_i] using hpoint (e.symm (a,v))
    _ = spent a + ∫⁻ v, cont (next a) (e.symm (a,v)) ∂ν := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := by
      rw [← hslice (next a) a]
      exact add_le_add (le_refl _) (hbound a)

theorem lintegral_oneCoordinate_continuation_upper
    {N : ℕ} {X : Fin N → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin N) {S : Type*}
    (total : (∀ j, X j) → ℝ≥0∞) (spent lower : X i → ℝ≥0∞)
    (next : X i → S) (cont : S → (∀ j, X j) → ℝ≥0∞)
    (htotal : Measurable total) (hcont : ∀ s, Measurable (cont s))
    (hindep : ∀ s x y, (∀ j, j ≠ i → x j = y j) → cont s x = cont s y)
    (hpoint : ∀ x, total x ≤ spent (x i) + cont (next (x i)) x)
    (hbound : ∀ a, (∫⁻ x, cont (next a) x ∂(Measure.pi μ)) ≤ lower a) :
    (∫⁻ x, total x ∂(Measure.pi μ)) ≤ ∫⁻ a, spent a + lower a ∂(μ i) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact @lintegral_oneCoordinate_continuation_upper_succ n X _ μ _ i S
      total spent lower next cont htotal hcont hindep hpoint hbound

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

noncomputable def failure01 (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) : ℝ≥0∞ :=
  if SuccessFrom I κ caps π st ω then 0 else 1

theorem measurable_failure01 (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) :
    Measurable (failure01 I κ caps π st) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_native_success I κ caps id measurable_id (fun _ => π)
    (fun _ => measurable_const) st

theorem failure01_tape_suffix (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω ω' : Sample I)
    (he : ∀ i : Fin N, st.stage ≤ i.val → ω i = ω' i) :
    failure01 I κ caps π st ω = failure01 I κ caps π st ω' := by
  have E : SuccessFrom I κ caps π st ω ↔ SuccessFrom I κ caps π st ω' := by
    simp only [SuccessFrom,native_run_tape_suffix I κ caps π st ω ω' _ he]
  by_cases h : SuccessFrom I κ caps π st ω
  · simp only [failure01,if_pos h,if_pos (E.mp h)]
  · simp only [failure01,if_neg h,if_neg (fun e => h (E.mpr e))]

theorem failure01_cut (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (n : ℕ) :
    failure01 I κ caps π st ω = failure01 I κ caps π (runFrom I κ caps π st ω n) ω := by
  have E := native_success_at_cut I κ caps π st ω n
  by_cases h : SuccessFrom I κ caps π st ω
  · simp only [failure01,if_pos h,if_pos (E.mp h)]
  · simp only [failure01,if_neg h,if_neg (fun e => h (E.mpr e))]

theorem failure01_probability (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) :
    (∫⁻ ω, failure01 I κ caps π st ω ∂(tapeLaw I)) =
      tapeLaw I {ω | ¬ SuccessFrom I κ caps π st ω} := by
  have HM : MeasurableSet {ω | ¬ SuccessFrom I κ caps π st ω} := (measurableSet_native_success I κ caps id measurable_id (fun _ => π)
    (fun _ => measurable_const) st).compl
  have E : failure01 I κ caps π st =
    {ω | ¬ SuccessFrom I κ caps π st ω}.indicator (fun _ => 1) := by
    funext ω
    by_cases h : SuccessFrom I κ caps π st ω
    · simp [failure01,h]
    · simp [failure01,h]
  rw [E,lintegral_indicator_const HM,one_mul]

noncomputable def referenceFillStage {I : Instance N q} (i : Fin N) (a : Bool × (ℕ → I.α i)) :
    Sample I :=
  Function.update (fun j => (false,fun _ => (I.P j false).support_nonempty.choose)) i a

@[simp] theorem referenceFillStage_eq {I : Instance N q} (i : Fin N)
    (a : Bool × (ℕ → I.α i)) : referenceFillStage i a i = a := by
  simp [referenceFillStage]

noncomputable def refCutBudget {I : Instance N q} (i : Fin N) (R : Finset (Fin q)) (r : ℝ) :
    RefCut I → ℝ≥0∞
  | .good _ => ENNReal.ofReal (goodChildRisk I i R r)
  | .bad _ _ => ENNReal.ofReal (badChildRisk I i R r)
  | .stuck | .abort => 1

noncomputable def refCutFailure (I : Instance N q)
    (π : History I → Action N q) : RefCut I → Sample I → ℝ≥0∞
  | .good s | .bad _ s => failure01 I .currentPay (noCaps N) π s
  | .stuck | .abort => fun _ => 1

theorem reference_localize_risk (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (st : State I) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (good : let π := refAction I sel none i₀ R₀ r₀; ∀ s, RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) →
      (∫⁻ ω, failure01 I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤
        ENNReal.ofReal (goodChildRisk I i R r))
    (bad : let π := refAction I sel none i₀ R₀ r₀; ∀ j ∈ I.S i ∩ R, ∀ s, RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1)
        (R.erase j) (badChildRisk I i R r) →
      (∫⁻ ω, failure01 I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤
        ENNReal.ofReal (badChildRisk I i R r)) :
    (∫⁻ ω, failure01 I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω ∂(tapeLaw I)) ≤
      ∫⁻ a, refCutBudget i R r (referenceCut I sel i R r st a) ∂(stageLaw I i) := by
  let π := refAction I sel none i₀ R₀ r₀
  let cut := referenceCut I sel i R r st
  let cont (c : RefCut I) : Sample I → ℝ≥0∞ :=
    if c ∈ range cut then refCutFailure I π c else fun _ => 0
  have ext_sound (a : Bool × (ℕ → I.α i)) :
      match cut a with
      | .stuck | .abort => ¬ SuccessFrom I .currentPay (noCaps N) π st (referenceFillStage i a)
      | .good t => RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) ∧
          ∃ n, runFrom I .currentPay (noCaps N) π st (referenceFillStage i a) n = t
      | .bad j t => j ∈ I.S i ∩ R ∧ rank I (i.val+1) (R.erase j) = db I i R ∧
          RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) ∧
          ∃ n, runFrom I .currentPay (noCaps N) π st (referenceFillStage i a) n = t := by
    have H := referenceCut_sound I sel hsel i₀ R₀ r₀ st i R r h (referenceFillStage i a)
    dsimp only at H
    have E : referenceCut I sel i R r st (referenceFillStage i a i) = cut a := by simp [cut]
    rw [E] at H
    cases e : cut a <;> rw [e] at H <;> exact H
  unfold tapeLaw
  simpa only [zero_add] using
    (lintegral_oneCoordinate_continuation_upper (stageLaw I) i
      (failure01 I .currentPay (noCaps N) π st) (fun _ => 0)
      (fun a => refCutBudget i R r (cut a)) cut cont
      (measurable_failure01 I .currentPay (noCaps N) π st)
      (by
        intro c
        unfold cont
        split
        · cases c
          · exact measurable_const
          · exact measurable_const
          · exact measurable_failure01 I .currentPay (noCaps N) π _
          · exact measurable_failure01 I .currentPay (noCaps N) π _
        · exact measurable_const)
      (by
        intro c ω ω' hω
        unfold cont
        split
        next hreach =>
          obtain ⟨a,ha⟩ := hreach
          have H := ext_sound a
          rw [ha] at H
          cases c with
          | stuck => rfl
          | abort => rfl
          | good t =>
            have hs := H.1.stage
            apply failure01_tape_suffix
            intro j hj
            exact hω j (by
              intro e
              subst j
              omega)
          | bad j t =>
            have hs := H.2.2.1.stage
            apply failure01_tape_suffix
            intro j' hj
            exact hω j' (by
              intro e
              subst j'
              omega)
        next _ => rfl)
      (by
        intro ω
        rw [show cont (cut (ω i)) = refCutFailure I π (cut (ω i)) by
          unfold cont
          rw [if_pos ⟨ω i,rfl⟩]]
        have H := referenceCut_sound I sel hsel i₀ R₀ r₀ st i R r h ω
        dsimp only at H
        change (match cut (ω i) with
          | .stuck | .abort => ¬ SuccessFrom I .currentPay (noCaps N) π st ω
          | .good t => RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) ∧
              ∃ n, runFrom I .currentPay (noCaps N) π st ω n = t
          | .bad j t => j ∈ I.S i ∩ R ∧ rank I (i.val+1) (R.erase j) = db I i R ∧
              RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) ∧
              ∃ n, runFrom I .currentPay (noCaps N) π st ω n = t) at H
        cases e : cut (ω i) with
        | stuck => rw [e] at H; simp [failure01,H,refCutFailure]
        | abort => rw [e] at H; simp [failure01,H,refCutFailure]
        | good t =>
          rw [e] at H
          obtain ⟨_,n,hn⟩ := H
          rw [failure01_cut I .currentPay (noCaps N) π st ω n,hn]
          simp [refCutFailure]
        | bad j t =>
          rw [e] at H
          obtain ⟨_,_,_,n,hn⟩ := H
          rw [failure01_cut I .currentPay (noCaps N) π st ω n,hn]
          simp [refCutFailure])
      (by
        intro a
        unfold cont
        rw [if_pos ⟨a,rfl⟩]
        have H := ext_sound a
        cases e : cut a with
        | stuck => simp [refCutFailure,refCutBudget]
        | abort => simp [refCutFailure,refCutBudget]
        | good t => rw [e] at H; exact good t H.1
        | bad j t => rw [e] at H; exact bad j H.1 t H.2.2.1))

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

local instance {α : Type} : MeasurableSpace (List α) := ⊤
local instance {α : Type} : DiscreteMeasurableSpace (List α) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Option Bool) := ⊤
local instance : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ => trivial⟩

theorem measurable_tapePrefix {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) :
    Measurable (fun t : ℕ → α => tapePrefix t n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have H (t : ℕ → α) : tapePrefix t (n+1) = tapePrefix t n ++ [t n] := by
      simp [tapePrefix,List.range_succ,List.map_append]
    simp only [H]
    exact (measurable_of_countable (fun z : List α × α => z.1 ++ [z.2])).comp
      (ih.prodMk (measurable_pi_apply n))

theorem measurableSet_no_local_stop {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (rule : List α → Option Bool) :
    MeasurableSet {t : ℕ → α | ¬ ∃ n, (rule (tapePrefix t n)).isSome} := by
  have E : {t : ℕ → α | ¬ ∃ n, (rule (tapePrefix t n)).isSome} =
      ⋂ n, (fun t : ℕ → α => tapePrefix t n) ⁻¹' {w | ¬ (rule w).isSome} := by
    ext t
    simp [not_exists]
  rw [E]
  exact MeasurableSet.iInter fun n => measurable_tapePrefix n (by trivial)

theorem stopped_none_equiv {α : Type} (rule : List α → Option Bool) (t : ℕ → α) :
    decisionOf rule t = none ↔ ¬ ∃ n, (rule (tapePrefix t n)).isSome := by
  unfold decisionOf
  split
  next h =>
    simp only [h,not_true_eq_false,iff_false]
    exact Option.isSome_iff_ne_none.mp (Nat.find_spec h)
  next h => simp [h]

theorem no_local_stop_measure_zero {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (rule : List α → Option Bool) (μ : Measure (ℕ → α))
    (c : ℝ≥0∞) (hc : c ≠ 0)
    (hcost : (∫⁻ t, c * (stopTime rule t : ℝ≥0∞) ∂μ) ≠ ⊤) :
    μ {t | ¬ ∃ n, (rule (tapePrefix t n)).isSome} = 0 := by
  let S := {t : ℕ → α | ¬ ∃ n, (rule (tapePrefix t n)).isSome}
  have hS : MeasurableSet S := measurableSet_no_local_stop rule
  change μ S = 0
  by_contra hn
  have H : (∫⁻ t, S.indicator (fun _ => (⊤ : ℝ≥0∞)) t ∂μ) ≤
      ∫⁻ t, c * (stopTime rule t : ℝ≥0∞) ∂μ := by
    apply lintegral_mono
    intro t
    by_cases h : t ∈ S
    · have h' : ¬ ∃ n, (rule (tapePrefix t n)).isSome := h
      rw [indicator_of_mem h]
      dsimp only
      unfold stopTime
      rw [dif_neg h',ENat.toENNReal_top,ENNReal.mul_top hc]
    · simp [indicator_of_notMem h]
  rw [lintegral_indicator_const hS,ENNReal.top_mul hn] at H
  exact hcost (top_unique H)

theorem reference_local_stopping_ae (I : Instance N q) (i : Fin N)
    (rule : List (I.α i) → Option Bool)
    (H : ∀ x : Bool, (∫⁻ t, ENNReal.ofReal (I.c i) * (stopTime rule t : ℝ≥0∞)
      ∂(iidLaw I i x)) ≠ ⊤) :
    ∀ᵐ a ∂(stageLaw I i), (localChoice rule a.2).isSome := by
  let S := {t : ℕ → I.α i | ¬ ∃ n, (rule (tapePrefix t n)).isSome}
  have Hzero (x) : (iidLaw I i x) S = 0 :=
    no_local_stop_measure_zero rule (iidLaw I i x) _ (ENNReal.ofReal_pos.mpr (I.c_pos i)).ne' (H x)
  rw [ae_iff]
  have E : {a : Bool × (ℕ → I.α i) | ¬ (localChoice rule a.2).isSome} = univ ×ˢ S := by
    ext a
    simp only [Set.mem_setOf_eq,Set.mem_prod,Set.mem_univ,true_and,S]
    constructor
    · intro h
      have hh : localChoice rule a.2 = none := by
        cases e : localChoice rule a.2 <;> simp [e] at h ⊢
      rintro ⟨k,hk⟩
      simp [localChoice_none rule a.2 hh k] at hk
    · intro h
      unfold localChoice
      rw [dif_neg h]
      simp
  rw [E]
  simp [stageLaw,Measure.add_apply,Measure.smul_apply,Measure.prod_prod,Hzero]

theorem measurable_local_decision {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (rule : List α → Option Bool) :
    Measurable (fun t : ℕ → α => decisionOf rule t) := by
  apply measurable_to_countable'
  intro b
  cases b with
  | none =>
    have E : (fun t : ℕ → α => decisionOf rule t) ⁻¹' {none} =
        {t : ℕ → α | ¬ ∃ n, (rule (tapePrefix t n)).isSome} := by
      ext t
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_setOf_eq,stopped_none_equiv]
    rw [E]
    exact measurableSet_no_local_stop rule
  | some b =>
    let S (n : ℕ) := (fun t : ℕ → α => tapePrefix t n) ⁻¹' {ys | rule ys = some b}
    let T (k : ℕ) := (fun t : ℕ → α => tapePrefix t k) ⁻¹' {ys | rule ys = none}
    have E : (fun t : ℕ → α => decisionOf rule t) ⁻¹' {some b} =
        ⋃ n, S n ∩ (⋂ k < n, T k) := by
      ext t
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_iInter,Set.mem_inter_iff,
        Set.mem_setOf_eq,S,T]
      by_cases h : ∃ n, (rule (tapePrefix t n)).isSome
      · unfold decisionOf
        rw [dif_pos h]
        constructor
        · intro H
          refine ⟨Nat.find h,H,?_⟩
          intro k hk
          have HH := Nat.find_min h hk
          cases E : rule (tapePrefix t k)
          · rfl
          · exact (HH (by simp [E])).elim
        · rintro ⟨n,hn,H⟩
          have hLe := Nat.find_min' h (show (rule (tapePrefix t n)).isSome from by simp [hn])
          have E : Nat.find h = n := by
            by_contra he
            have hl := lt_of_le_of_ne hLe he
            have Hn := H _ hl
            have HH := Nat.find_spec h
            simp [Hn] at HH
          rw [E,hn]
      · unfold decisionOf
        rw [dif_neg h]
        constructor
        · simp
        · rintro ⟨k,hk,_⟩
          exact (h ⟨k,by simp [hk]⟩).elim
    rw [E]
    exact MeasurableSet.iUnion fun n => (measurable_tapePrefix n (by trivial)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun h => measurable_tapePrefix k (by trivial))

theorem measurableSet_stage_error (I : Instance N q) (i : Fin N)
    (rule : List (I.α i) → Option Bool) :
    MeasurableSet {a : Bool × (ℕ → I.α i) | decisionOf rule a.2 ≠ some a.1} := by
  have H := (measurable_local_decision rule).comp
    (measurable_snd : Measurable (Prod.snd : Bool × (ℕ → I.α i) → (ℕ → I.α i)))
  exact (measurableSet_eq_fun H ((measurable_of_countable (some : Bool → Option Bool)).comp measurable_fst)).compl

end ReferenceCostPK
end CausalFailureRank

end

section

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem pointMass_real_pos (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    0 < (I.P i x y).toReal := by
  exact ENNReal.toReal_pos (I.P_support i x y) ((I.P i x).apply_ne_top y)

theorem pointMass_real_sum (I : Instance N q) (i : Fin N) (x : Bool) :
    (∑ y, (I.P i x y).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun y _ => (I.P i x).apply_ne_top y)]
  have E : (∑ y : I.α i, I.P i x y) = 1 := by
    calc
      _ = ∑' y : I.α i, I.P i x y := (tsum_fintype (f := fun y : I.α i => I.P i x y)).symm
      _ = 1 := (I.P i x).tsum_coe
  rw [E, ENNReal.toReal_one]

theorem KL_positive (I : Instance N q) (i : Fin N) (x : Bool) : 0 < D I i x := by
  let p (y : I.α i) := (I.P i x y).toReal
  let r (y : I.α i) := (I.P i (!x) y).toReal
  have hp (y) : 0 < p y := pointMass_real_pos I i x y
  have hr (y) : 0 < r y := pointMass_real_pos I i (!x) y
  have hdiv (y) : 0 < r y / p y := div_pos (hr y) (hp y)
  have pdiff : ∃ y, r y ≠ p y := by
    by_contra h
    push_neg at h
    have H : I.P i (!x) = I.P i x := by
      ext y
      exact (ENNReal.toReal_eq_toReal_iff' ((I.P i (!x)).apply_ne_top y) ((I.P i x).apply_ne_top y)).mp (h y)
    cases x
    · exact I.P_ne i H.symm
    · exact I.P_ne i H
  obtain ⟨y,hy⟩ := pdiff
  have hd : r y / p y ≠ 1 := by
    intro he
    exact hy (by linarith [(div_eq_iff (hp y).ne').1 he])
  have hs : (∑ y, p y * Real.log (r y/p y)) < ∑ y, (r y-p y) := by
    apply Finset.sum_lt_sum
    · intro z hz
      have E := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hdiv z)) (hp z).le
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp z).ne'] using E
    · refine ⟨y,Finset.mem_univ _,?_⟩
      have E := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hdiv y) hd) (hp y)
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp y).ne'] using E
  have h0 : (∑ y, (r y - p y)) = 0 := by
    rw [Finset.sum_sub_distrib,pointMass_real_sum I i (!x),pointMass_real_sum I i x,sub_self]
  rw [h0] at hs
  unfold D
  change 0 < ∑ y, p y * Real.log (p y/r y)
  simp_rw [show ∀ z, p z/r z = (r z/p z)⁻¹ from fun z => by field_simp, Real.log_inv,mul_neg,Finset.sum_neg_distrib]
  linarith

noncomputable def boolPrior (I : Instance N q) (i : Fin N) (x : Bool) : ℝ :=
  if x then I.prior i else 1-I.prior i

noncomputable def historyMass (I : Instance N q) (i : Fin N) (x : Bool)
    (ys : List (I.α i)) : ℝ :=
  boolPrior I i x * (ys.map fun y => (I.P i x y).toReal).prod

theorem boolPrior_pos (I : Instance N q) (i : Fin N) (x : Bool) : 0 < boolPrior I i x := by
  cases x <;> simp [boolPrior, I.prior_pos i, I.prior_lt_one i, sub_pos]

theorem historyMass_pos (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    0 < historyMass I i x ys := by
  unfold historyMass
  apply mul_pos (boolPrior_pos I i x)
  induction ys with
  | nil => simp
  | cons y ys ih => simpa only [List.map_cons,List.prod_cons] using mul_pos (pointMass_real_pos I i x y) ih

theorem posterior_of_masses (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    posterior I i ys = historyMass I i true ys/(historyMass I i true ys + historyMass I i false ys) := by
  rfl

theorem one_sub_posterior (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    1 - posterior I i ys = historyMass I i false ys/(historyMass I i true ys + historyMass I i false ys) := by
  rw [posterior_of_masses]
  have h := add_pos (historyMass_pos I i true ys) (historyMass_pos I i false ys)
  field_simp [h.ne']
  ring

noncomputable def logOdds (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) : ℝ :=
  Real.log (historyMass I i x ys / historyMass I i (!x) ys)

noncomputable def logIncrement (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) : ℝ :=
  Real.log ((I.P i x y).toReal / (I.P i (!x) y).toReal)

theorem historyMass_append_singleton (I : Instance N q) (i : Fin N) (x : Bool)
    (ys : List (I.α i)) (y : I.α i) :
    historyMass I i x (ys ++ [y]) = historyMass I i x ys * (I.P i x y).toReal := by
  simp [historyMass,List.prod_append,mul_assoc]

theorem logOdds_step (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) (y : I.α i) :
    logOdds I i x (ys ++ [y]) = logOdds I i x ys + logIncrement I i x y := by
  unfold logOdds logIncrement
  rw [historyMass_append_singleton,historyMass_append_singleton,mul_div_mul_comm,
    Real.log_mul (div_pos (historyMass_pos I i x ys) (historyMass_pos I i (!x) ys)).ne'
      (div_pos (pointMass_real_pos I i x y) (pointMass_real_pos I i (!x) y)).ne']

theorem logOdds_alive_le (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (hp : 0 < p)
    (ys : List (I.α i)) (h : sprtRule I i p ys = none) :
    logOdds I i x ys ≤ Real.log (1/p) := by
  classical
  have hn : p < min (posterior I i ys) (1-posterior I i ys) := by
    unfold sprtRule at h
    split at h
    · contradiction
    · exact lt_of_not_ge (by assumption)
  rw [lt_min_iff,one_sub_posterior,posterior_of_masses] at hn
  let a := historyMass I i x ys
  let b := historyMass I i (!x) ys
  have ha : 0 < a := historyMass_pos I i x ys
  have hb : 0 < b := historyMass_pos I i (!x) ys
  have hb' : p < b/(a+b) := by
    cases x
    · simpa [a,b,add_comm] using hn.1
    · simpa [a,b] using hn.2
  have C : p*(a+b) < b := (lt_div_iff₀ (add_pos ha hb)).mp hb'
  have A : p*a ≤ b := by nlinarith [mul_pos hp hb]
  apply Real.log_le_log (div_pos ha hb)
  exact (div_le_div_iff₀ hb hp).2 (by simpa [mul_comm] using A)

end ReferenceCostPK
end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

noncomputable def clippedDuration {α : Type} (rule : List α → Option Bool)
    (tape : ℕ → α) (n : ℕ) : ℕ :=
  if h : ∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome then Nat.find h else n

theorem clipped_le {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    clippedDuration rule tape n ≤ n := by
  unfold clippedDuration
  split
  next h => exact (Nat.find_spec h).1
  · exact le_rfl

theorem clipped_before {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n k : ℕ)
    (hk : k < clippedDuration rule tape n) : rule (tapePrefix tape k) = none := by
  have H : k ≤ n := hk.le.trans (clipped_le rule tape n)
  by_contra hn
  have hn' : (rule (tapePrefix tape k)).isSome := Option.isSome_iff_ne_none.mpr hn
  unfold clippedDuration at hk
  split at hk
  next h => exact Nat.find_min h hk ⟨H,hn'⟩
  next h => exact h ⟨k,H,hn'⟩

theorem clipped_eq_min {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    (clippedDuration rule tape n : ℕ∞) = min (stopTime rule tape) n := by
  classical
  by_cases H : ∃ k, (rule (tapePrefix tape k)).isSome
  · rw [stopTime,dif_pos H]
    by_cases M : Nat.find H ≤ n
    · have h : ∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := ⟨_,M,Nat.find_spec H⟩
      rw [clippedDuration,dif_pos h,min_eq_left (by exact_mod_cast M)]
      congr 1
      exact le_antisymm (Nat.find_min' h ⟨M,Nat.find_spec H⟩) (Nat.find_min' H (Nat.find_spec h).2)
    · have h : ¬∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := by
        rintro ⟨k,hk,hS⟩
        exact M ((Nat.find_min' H hS).trans hk)
      rw [clippedDuration,dif_neg h,min_eq_right (by exact_mod_cast (not_le.mp M).le)]
  · have h : ¬∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := fun ⟨k,_,Hk⟩ => H ⟨k,Hk⟩
    rw [clippedDuration,dif_neg h,stopTime,dif_neg H,min_eq_right le_top]

theorem tapePrefix_step {α : Type} (tape : ℕ → α) (k : ℕ) :
    tapePrefix tape (k+1) = tapePrefix tape k ++ [tape k] := by
  simp [tapePrefix,List.range_succ,List.map_append]

theorem logOdds_prefix_walk (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (k : ℕ) :
    logOdds I i x (tapePrefix tape k) =
      logOdds I i x [] + ∑ j ∈ Finset.range k, logIncrement I i x (tape j) := by
  induction k with
  | zero => simp [tapePrefix]
  | succ k ih =>
    rw [tapePrefix_step,logOdds_step,ih,Finset.sum_range_succ,add_assoc]

noncomputable def maxIncrement (I : Instance N q) (i : Fin N) : ℝ :=
  ∑ x : Bool, ∑ y : I.α i, |logIncrement I i x y|

theorem maxIncrement_nonneg (I : Instance N q) (i : Fin N) : 0 ≤ maxIncrement I i := by
  unfold maxIncrement
  positivity

theorem increment_le_max (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    logIncrement I i x y ≤ maxIncrement I i := by
  unfold maxIncrement
  refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun z : I.α i =>
    |logIncrement I i x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans ?_)
  exact Finset.single_le_sum (f := fun b : Bool => ∑ y : I.α i, |logIncrement I i b y|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem stopped_walk_le (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (hp : 0 < p)
    (hP : p ≤ 1) (tape : ℕ → I.α i) (n : ℕ) :
    (∑ j ∈ Finset.range (clippedDuration (sprtRule I i p) tape n),
      logIncrement I i x (tape j)) ≤ Real.log (1/p) + (maxIncrement I i + |logOdds I i x []|) := by
  generalize he : clippedDuration (sprtRule I i p) tape n = t
  cases t with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have hlog := Real.log_nonneg ((le_div_iff₀ hp).2 (by simpa using hP))
    linarith [maxIncrement_nonneg I i,abs_nonneg (logOdds I i x [])]
  | succ k =>
    have H := clipped_before (sprtRule I i p) tape n k (by rw [he]; omega)
    have C := logOdds_alive_le I i x p hp (tapePrefix tape k) H
    rw [logOdds_prefix_walk I i x tape k] at C
    have B := increment_le_max I i x (tape k)
    rw [Finset.sum_range_succ]
    linarith [neg_abs_le (logOdds I i x [])]

end ReferenceCostPK
end CausalFailureRank
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

def prefixFiber {α : Type} (tape : ℕ → α) (n : ℕ) : Set (ℕ → α) :=
  {ω | tapePrefix ω n = tapePrefix tape n}

theorem prefixFiber_pi {α : Type} (tape : ℕ → α) (n : ℕ) :
    prefixFiber tape n = (↑(Finset.range n) : Set ℕ).pi (fun j => {tape j}) := by
  ext ω
  simp [prefixFiber,tapePrefix,List.map_inj_left]

theorem prefixFiber_meas {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (tape : ℕ → α) (n : ℕ) : MeasurableSet (prefixFiber tape n) := by
  rw [prefixFiber_pi]
  exact MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ => measurableSet_singleton _)

theorem iid_prefixFiber (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    iidLaw I i x (prefixFiber tape n) = ∏ j ∈ Finset.range n, I.P i x (tape j) := by
  unfold iidLaw
  rw [prefixFiber_pi,Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton (tape j))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem tapePrefix_prod {α β : Type} [CommMonoid β] (tape : ℕ → α) (f : α → β) (n : ℕ) :
    ((tapePrefix tape n).map f).prod = ∏ j ∈ Finset.range n, f (tape j) := by
  induction n with
  | zero => simp [tapePrefix]
  | succ k ih => rw [tapePrefix_step,List.map_append,List.prod_append,ih,Finset.prod_range_succ]; simp

theorem iid_prefixFiber_real (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    (iidLaw I i x (prefixFiber tape n)).toReal =
      ((tapePrefix tape n).map fun y => (I.P i x y).toReal).prod := by
  rw [iid_prefixFiber, ENNReal.toReal_prod,tapePrefix_prod]

theorem stage_prefix_atom (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    (stageLaw I i) (({x} : Set Bool) ×ˢ prefixFiber tape n) =
      ENNReal.ofReal (historyMass I i x (tapePrefix tape n)) := by
  have E := iid_prefixFiber_real I i x tape n
  have ht : iidLaw I i x (prefixFiber tape n) ≠ ⊤ := measure_ne_top _ _
  rw [stageLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.prod_prod,Measure.prod_prod]
  rw [historyMass,← E,ENNReal.ofReal_mul (boolPrior_pos I i x).le,ENNReal.ofReal_toReal ht]
  cases x <;> simp [boolPrior]

theorem iid_coordinate_map (I : Instance N q) (i : Fin N) (x : Bool) (j : ℕ) :
    (iidLaw I i x).map (fun tape => tape j) = (I.P i x).toMeasure := by
  unfold iidLaw
  exact Measure.infinitePi_map_eval _ j

theorem iid_coordinates_indep (I : Instance N q) (i : Fin N) (x : Bool) :
    iIndepFun (fun (j : ℕ) (tape : ℕ → I.α i) => tape j) (iidLaw I i x) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)).mpr
  rw [show (fun (ω : ℕ → I.α i) j => ω j) = id by rfl, Measure.map_id]
  simp_rw [iid_coordinate_map]
  rfl

theorem clipped_least_guard {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n k : ℕ) :
    k < clippedDuration rule tape n ↔ k < n ∧ ∀ j ≤ k, rule (tapePrefix tape j) = none := by
  constructor
  · intro h
    exact ⟨h.trans_le (clipped_le rule tape n),fun j hj => clipped_before rule tape n j (hj.trans_lt h)⟩
  · rintro ⟨h,hj⟩
    unfold clippedDuration
    split
    next H =>
      by_contra hn
      have hh := Nat.find_spec H
      simp only [hj _ (Nat.le_of_not_gt hn),Option.isSome_none,Bool.false_eq_true] at hh
      exact hh.2
    next H => exact h

end ReferenceCostPK
end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem sprt_wrong_mass_le (I : Instance N q) (i : Fin N) (p : ℝ) (ys : List (I.α i))
    (x : Bool) (hc : sprtRule I i p ys = some x) :
    historyMass I i (!x) ys ≤ p*(historyMass I i true ys + historyMass I i false ys) := by
  let a := historyMass I i true ys
  let b := historyMass I i false ys
  have H : 0 < a+b := add_pos (historyMass_pos I i true ys) (historyMass_pos I i false ys)
  unfold sprtRule at hc
  split at hc
  next ok =>
    injection hc with h
    have e₁ : posterior I i ys = a/(a+b) := posterior_of_masses I i ys
    have e₂ : 1 - posterior I i ys = b/(a+b) := one_sub_posterior I i ys
    cases x
    · have hp : posterior I i ys < 1/2 := lt_of_not_ge (of_decide_eq_false h)
      have HH : posterior I i ys ≤ 1 - posterior I i ys := by linarith
      rw [min_eq_left HH,e₁] at ok
      exact (div_le_iff₀ H).mp ok
    · have hp : (1/2 : ℝ) ≤ posterior I i ys := of_decide_eq_true h
      have HH : 1-posterior I i ys ≤ posterior I i ys := by linarith
      rw [min_eq_right HH,e₂] at ok
      exact (div_le_iff₀ H).mp ok
  next hn => contradiction

theorem sprt_wrong_atom_le (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 ≤ p)
    (tape : ℕ → I.α i) (n : ℕ) (x : Bool) (hc : sprtRule I i p (tapePrefix tape n) = some x) :
    (stageLaw I i) (({!x} : Set Bool) ×ˢ prefixFiber tape n) ≤
      ENNReal.ofReal p * ((stageLaw I i) (({true} : Set Bool) ×ˢ prefixFiber tape n) +
        (stageLaw I i) (({false} : Set Bool) ×ˢ prefixFiber tape n)) := by
  rw [stage_prefix_atom,stage_prefix_atom,stage_prefix_atom,
    ← ENNReal.ofReal_add (historyMass_pos I i true _).le (historyMass_pos I i false _).le,
    ← ENNReal.ofReal_mul hp]
  exact ENNReal.ofReal_le_ofReal (sprt_wrong_mass_le I i p _ x hc)

theorem identicalPrefix_before {α : Type} (u v : ℕ → α) (m n : ℕ) (hle : m ≤ n)
    (h : tapePrefix u n = tapePrefix v n) : tapePrefix u m = tapePrefix v m := by
  unfold tapePrefix at *
  rw [List.map_inj_left] at h ⊢
  intro j hj
  exact h j (List.mem_range.mpr ((List.mem_range.mp hj).trans_le hle))

theorem first_stop_prefix_decision {α : Type} (rule : List α → Option Bool)
    (tape t : ℕ → α) (n : ℕ) (x : Bool) (h : rule (tapePrefix tape n) = some x)
    (hbefore : ∀ j < n, rule (tapePrefix tape j) = none) (hp : t ∈ prefixFiber tape n) :
    decisionOf rule t = some x := by
  have hcur : rule (tapePrefix t n) = some x := hp ▸ h
  have H : ∃ k, (rule (tapePrefix t k)).isSome := ⟨n,by simp [hcur]⟩
  have hfind : Nat.find H = n := by
    refine le_antisymm (Nat.find_min' H (by simp [hcur])) ?_
    by_contra ht
    have hl := Nat.find_spec H
    have HB := identicalPrefix_before t tape (Nat.find H) n (Nat.le_of_not_ge ht) hp
    rw [HB,hbefore _ (Nat.lt_of_not_ge ht)] at hl
    simp at hl
  rw [decisionOf,dif_pos H,hfind,hcur]

end ReferenceCostPK
end CausalFailureRank
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

noncomputable def sampleFlag {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (k : ℕ) : ℝ :=
  if ∀ j ≤ k, rule (tapePrefix tape j) = none then 1 else 0

def extendFin {α : Type} {k : ℕ} (a : α) (x : Fin k → α) (j : ℕ) : α :=
  if h : j < k then x ⟨j,h⟩ else a

theorem sampleFlag_local {α : Type} (rule : List α → Option Bool) (x y : ℕ → α) (k : ℕ)
    (h : ∀ j < k, x j = y j) : sampleFlag rule x k = sampleFlag rule y k := by
  have E (j : ℕ) (hj : j ≤ k) : tapePrefix x j = tapePrefix y j := by
    exact List.map_inj_left.mpr fun t ht => h t ((List.mem_range.mp ht).trans_le hj)
  unfold sampleFlag
  congr 1
  exact propext (forall_congr' fun j => forall_congr' fun hj => by rw [E j hj])

theorem sampleFlag_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (k : ℕ) :
    Measurable fun tape : ℕ → α => sampleFlag rule tape k := by
  let F (z : Fin k → α) := sampleFlag rule (extendFin a z) k
  have mF : Measurable F := measurable_of_countable _
  have E : (fun tape : ℕ → α => sampleFlag rule tape k) = F ∘ (fun tape (j : Fin k) => tape j) := by
    funext tape
    apply sampleFlag_local
    intro j hj
    simp [extendFin,hj]
  rw [E]
  exact mF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem sampleFlag_indep {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (g : α → ℝ) (k : ℕ) (μ : Measure (ℕ → α))
    (hind : iIndepFun (fun (t : ℕ) (ω : ℕ → α) => ω t) μ) :
    IndepFun (fun tape : ℕ → α => sampleFlag rule tape k) (fun tape : ℕ → α => g (tape k)) μ := by
  let A := Finset.range k
  let B : Finset ℕ := {k}
  have HH : Disjoint A B := by simp [A,B]
  let f (z : A → α) (t : Fin k) := z ⟨t,Finset.mem_range.mpr t.isLt⟩
  let G (z : B → α) := z ⟨k,Finset.mem_singleton_self k⟩
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hg : Measurable G := measurable_pi_apply _
  let Y (z : Fin k → α) := sampleFlag rule (extendFin a z) k
  have mY : Measurable Y := measurable_of_countable _
  have hG : Measurable g := measurable_of_countable _
  have H := ((hind.indepFun_finset A B HH (fun _ => measurable_pi_apply _)).comp hf hg).comp mY hG
  have E : (fun tape : ℕ → α => sampleFlag rule tape k) = Y ∘ (fun tape (j : Fin k) => tape j) := by
    funext tape
    apply sampleFlag_local
    intro j hj
    simp [extendFin,hj]
  rw [E]
  exact H

theorem sampleFlag_sum {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ)
    (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, sampleFlag rule tape k * g k) =
      ∑ k ∈ Finset.range (clippedDuration rule tape n), g k := by
  let m := clippedDuration rule tape n
  have hm := clipped_le rule tape n
  calc
    _ = ∑ k ∈ Finset.range n, if k < m then g k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      have H : k < m ↔ ∀ j ≤ k, rule (tapePrefix tape j) = none :=
        (clipped_least_guard rule tape n k).trans (and_iff_right h)
      by_cases hK : k < m <;> simp [sampleFlag,← H,hK]
    _ = ∑ k ∈ Finset.range m, if k < m then g k else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
      intro k _ h
      rw [if_neg (by simpa only [Finset.mem_range] using h)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k h
      rw [if_pos (Finset.mem_range.mp h)]

theorem logIncrement_abs_le (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    |logIncrement I i x y| ≤ maxIncrement I i := by
  unfold maxIncrement
  refine (Finset.single_le_sum (f := fun z : I.α i =>
    |logIncrement I i x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans ?_
  exact Finset.single_le_sum (f := fun b : Bool => ∑ y : I.α i, |logIncrement I i b y|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem iid_increment_mean (I : Instance N q) (i : Fin N) (x : Bool) (k : ℕ) :
    (∫ tape, logIncrement I i x (tape k) ∂iidLaw I i x) = D I i x := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    (measurable_of_countable (logIncrement I i x)).aestronglyMeasurable, iid_coordinate_map]
  rw [integral_fintype .of_finite]
  unfold D
  congr with y
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

end ReferenceCostPK
end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem iid_wald_clipped (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (n : ℕ) :
    (∫ tape, ∑ k ∈ Finset.range (clippedDuration (sprtRule I i p) tape n),
      logIncrement I i x (tape k) ∂iidLaw I i x) =
    (∫ tape, (clippedDuration (sprtRule I i p) tape n : ℝ) ∂iidLaw I i x) * D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let rule := sprtRule I i p
  let μ := iidLaw I i x
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fM : ∀ k, Measurable (F k) := sampleFlag_meas a rule
  have gM (k : ℕ) : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
  have fB (k : ℕ) (tape : ℕ → I.α i) : ‖F k tape‖ ≤ 1 := by
    unfold F sampleFlag
    split <;> norm_num
  have fI (k : ℕ) : Integrable (F k) μ := (integrable_const (1 : ℝ)).mono'
    (fM k).aestronglyMeasurable (Eventually.of_forall fun tape => by simpa using fB k tape)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    apply (integrable_const (maxIncrement I i)).mono' ((fM k).mul (gM k)).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    exact (mul_le_mul_of_nonneg_right (fB k tape) (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  have E1 (tape : ℕ → I.α i) :
      (∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k)) =
        ∑ k ∈ Finset.range n, F k tape * G k tape :=
    (sampleFlag_sum rule tape n (fun k => logIncrement I i x (tape k))).symm
  have E2 (tape : ℕ → I.α i) : (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, F k tape := by
    have H := (sampleFlag_sum rule tape n (fun _ => 1)).symm
    simpa [F] using H
  change (∫ tape, ∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k) ∂μ) =
    (∫ tape, (clippedDuration rule tape n : ℝ) ∂μ) * D I i x
  simp_rw [E1,E2]
  rw [integral_finset_sum _ (fun k _ => fgI k),integral_finset_sum _ (fun k _ => fI k),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have H := sampleFlag_indep a rule (logIncrement I i x) k μ (iid_coordinates_indep I i x)
  rw [H.integral_fun_mul_eq_mul_integral (fM k).aestronglyMeasurable (gM k).aestronglyMeasurable]
  rw [iid_increment_mean]

theorem iid_clipped_real_cost (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) (n : ℕ) :
    (∫ tape, (clippedDuration (sprtRule I i p) tape n : ℝ) ∂iidLaw I i x) ≤
      (Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)) / D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let μ := iidLaw I i x
  let rule := sprtRule I i p
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    have fM : Measurable (F k) := sampleFlag_meas a rule k
    have gM : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
    apply (integrable_const (maxIncrement I i)).mono' (fM.mul gM).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    have fB : ‖F k tape‖ ≤ 1 := by unfold F sampleFlag; split <;> norm_num
    exact (mul_le_mul_of_nonneg_right fB (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  let C := Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)
  have hC : ∀ tape, (∑ k ∈ Finset.range (clippedDuration rule tape n), G k tape) ≤ C := by
    intro tape
    have H := stopped_walk_le I i x p hp hP tape n
    have B : |logOdds I i x []| ≤ ∑ b : Bool, |logOdds I i b []| :=
      Finset.single_le_sum (f := fun b : Bool => |logOdds I i b []|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    exact H.trans (add_le_add_right (add_le_add_right B _) _)
  have EI : Integrable (fun tape => ∑ k ∈ Finset.range (clippedDuration rule tape n), G k tape) μ := by
    simp_rw [← sampleFlag_sum rule _ n]
    exact integrable_finset_sum _ (fun k _ => fgI k)
  have Hb := integral_mono_ae EI (integrable_const C) (Eventually.of_forall hC)
  rw [iid_wald_clipped I i x p n] at Hb
  apply (le_div_iff₀ (KL_positive I i x)).2
  simpa only [integral_const,probReal_univ,one_smul] using Hb

end ReferenceCostPK
end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem clipped_real_repr {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, sampleFlag rule tape k := by
  simpa using (sampleFlag_sum rule tape n (fun _ => 1)).symm

theorem clipped_real_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (n : ℕ) :
    Measurable fun tape : ℕ → α => (clippedDuration rule tape n : ℝ) := by
  simp_rw [clipped_real_repr]
  exact Finset.measurable_fun_sum _ (fun j _ => sampleFlag_meas a rule j)

theorem clipped_nat_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (n : ℕ) :
    Measurable fun tape : ℕ → α => (clippedDuration rule tape n : ENNReal) := by
  simp_rw [← ENNReal.ofReal_natCast]
  exact (clipped_real_meas a rule n).ennreal_ofReal

theorem clipped_ennreal_sup {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    (⨆ n, (clippedDuration rule tape n : ENNReal)) = (stopTime rule tape : ENNReal) := by
  by_cases H : ∃ k, (rule (tapePrefix tape k)).isSome
  · have E : stopTime rule tape = (Nat.find H : ℕ∞) := by rw [stopTime,dif_pos H]
    rw [E,ENat.toENNReal_coe]
    apply le_antisymm
    · apply iSup_le
      intro n
      have hh := (clipped_eq_min rule tape n).le.trans (min_le_left _ _)
      rw [E] at hh
      exact_mod_cast hh
    · have hh := clipped_eq_min rule tape (Nat.find H)
      rw [E,min_self] at hh
      have J : clippedDuration rule tape (Nat.find H) = Nat.find H := by exact_mod_cast hh
      rw [← J]
      exact le_iSup (fun n => (clippedDuration rule tape n : ENNReal)) _
  · have E : stopTime rule tape = ⊤ := by rw [stopTime,dif_neg H]
    have J (n : ℕ) : clippedDuration rule tape n = n := by
      unfold clippedDuration
      split
      next h => exact (H ⟨Nat.find h,(Nat.find_spec h).2⟩).elim
      next h => rfl
    simp_rw [J,E,ENNReal.iSup_natCast,ENat.toENNReal_top]

theorem sprt_stop_meas (I : Instance N q) (i : Fin N) (p : ℝ) :
    Measurable fun tape => (stopTime (sprtRule I i p) tape : ENNReal) := by
  obtain ⟨a,_⟩ := (I.P i true).support_nonempty
  simp_rw [← clipped_ennreal_sup (sprtRule I i p)]
  exact Measurable.iSup fun n => clipped_nat_meas a (sprtRule I i p) n

theorem iid_stop_expectation (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    (∫⁻ tape, (stopTime (sprtRule I i p) tape : ENNReal) ∂iidLaw I i x) ≤
      ENNReal.ofReal ((Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)) / D I i x) := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let rule := sprtRule I i p
  let μ := iidLaw I i x
  have monot : Monotone (fun n tape => (clippedDuration rule tape n : ENNReal)) := by
    intro m n h tape
    have H : (clippedDuration rule tape m : ℕ∞) ≤ (clippedDuration rule tape n : ℕ∞) := by
      rw [clipped_eq_min,clipped_eq_min]
      exact min_le_min le_rfl (by exact_mod_cast h)
    change (clippedDuration rule tape m : ENNReal) ≤ (clippedDuration rule tape n : ENNReal)
    exact_mod_cast H
  have hm := clipped_nat_meas a rule
  change (∫⁻ tape, (stopTime rule tape : ENNReal) ∂μ) ≤ _
  simp_rw [← clipped_ennreal_sup rule]
  rw [lintegral_iSup hm monot]
  apply iSup_le
  intro n
  have int : Integrable (fun tape => (clippedDuration rule tape n : ℝ)) μ := by
    apply (integrable_const (n:ℝ)).mono' (clipped_real_meas a rule n).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖(clippedDuration rule tape n : ℝ)‖ ≤ (n:ℝ)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact
      (show (clippedDuration rule tape n : ℝ) ≤ n by exact_mod_cast clipped_le rule tape n)
  simp_rw [← ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal int
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (iid_clipped_real_cost I i x p hp hP n)

theorem iid_never_stop_zero (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    iidLaw I i x {tape | stopTime (sprtRule I i p) tape = ⊤} = 0 := by
  have h := iid_stop_expectation I i x p hp hP
  simpa only [ENat.toENNReal_eq_top] using
    measure_eq_top_of_lintegral_ne_top (sprt_stop_meas I i p).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

end ReferenceCostPK
end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK

def FirstStopWitness {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) (x : Bool) : Prop :=
  rule (tapePrefix tape n) = some x ∧ ∀ j < n, rule (tapePrefix tape j) = none

def StopWords {α : Type} (rule : List α → Option Bool) :=
  {ys : List α // ∃ (tape : ℕ → α) (x : Bool),
    tapePrefix tape ys.length = ys ∧ FirstStopWitness rule tape ys.length x}

noncomputable def StopWords.rep {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) : ℕ → α :=
  Classical.choose ys.property

noncomputable def StopWords.winner {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) : Bool :=
  Classical.choose (Classical.choose_spec ys.property)

theorem StopWords.rep_spec {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) :
    tapePrefix ys.rep ys.val.length = ys.val ∧ FirstStopWitness rule ys.rep ys.val.length ys.winner :=
  Classical.choose_spec (Classical.choose_spec ys.property)

theorem stopWitness_same_time {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    {m n : ℕ} {a b : Bool} (h : FirstStopWitness rule tape m a) (h' : FirstStopWitness rule tape n b) :
    m = n := by
  apply le_antisymm
  · by_contra hb
    have H := h.2 n (Nat.lt_of_not_ge hb)
    rw [h'.1] at H
    contradiction
  · by_contra hb
    have H := h'.2 m (Nat.lt_of_not_ge hb)
    rw [h.1] at H
    contradiction

theorem words_fiber_pairwise {α : Type} (rule : List α → Option Bool) :
    Pairwise (fun a b : StopWords rule => Disjoint (prefixFiber a.rep a.val.length)
      (prefixFiber b.rep b.val.length)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro tape ha hb
  have E : tapePrefix tape a.val.length = a.val := ha.trans a.rep_spec.1
  have E' : tapePrefix tape b.val.length = b.val := hb.trans b.rep_spec.1
  have HA : FirstStopWitness rule tape a.val.length a.winner := by
    refine ⟨?_,fun j hj => ?_⟩
    · change rule (tapePrefix tape a.val.length) = some a.winner
      rw [show tapePrefix tape a.val.length = tapePrefix a.rep a.val.length from ha]
      exact a.rep_spec.2.1
    · rw [identicalPrefix_before tape a.rep j a.val.length hj.le ha]
      exact a.rep_spec.2.2 j hj
  have HB : FirstStopWitness rule tape b.val.length b.winner := by
    refine ⟨?_,fun j hj => ?_⟩
    · change rule (tapePrefix tape b.val.length) = some b.winner
      rw [show tapePrefix tape b.val.length = tapePrefix b.rep b.val.length from hb]
      exact b.rep_spec.2.1
    · rw [identicalPrefix_before tape b.rep j b.val.length hj.le hb]
      exact b.rep_spec.2.2 j hj
  have H := stopWitness_same_time rule tape HA HB
  exact hab (Subtype.ext (E.symm.trans ((congrArg (tapePrefix tape) H).trans E')))

theorem leaf_of_finite_stop {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (hs : stopTime rule tape ≠ ⊤) :
    ∃ ys : StopWords rule, tape ∈ prefixFiber ys.rep ys.val.length := by
  have H : ∃ k, (rule (tapePrefix tape k)).isSome := by
    by_contra hn
    exact hs (by rw [stopTime,dif_neg hn])
  let n := Nat.find H
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (Nat.find_spec H)
  have he : (tapePrefix tape n).length = n := by simp [tapePrefix]
  have hw : FirstStopWitness rule tape n x := by
    refine ⟨hx,fun j hj => ?_⟩
    exact not_not.mp (Option.isSome_iff_ne_none.not.mp (Nat.find_min H hj))
  have e : ∃ (t : ℕ → α) (b : Bool), tapePrefix t (tapePrefix tape n).length = tapePrefix tape n ∧
      FirstStopWitness rule t (tapePrefix tape n).length b := ⟨tape,x,by rw [he]; exact ⟨rfl,hw⟩⟩
  let ys : StopWords rule := ⟨_,e⟩
  refine ⟨ys,?_⟩
  change tapePrefix tape (tapePrefix tape n).length = tapePrefix ys.rep ys.val.length
  rw [ys.rep_spec.1,he]
end ReferenceCostPK
end CausalFailureRank
end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem stage_never_stop_zero (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    stageLaw I i {w | stopTime (sprtRule I i p) w.2 = ⊤} = 0 := by
  let S : Set (ℕ → I.α i) := {w | stopTime (sprtRule I i p) w = ⊤}
  have SM : MeasurableSet S := by
    change MeasurableSet {w | stopTime (sprtRule I i p) w = ⊤}
    simp_rw [← ENat.toENNReal_eq_top]
    exact (sprt_stop_meas I i p) (measurableSet_singleton _)
  have E : {w | stopTime (sprtRule I i p) w.2 = ⊤} = (Set.univ : Set Bool) ×ˢ S := by
    ext w
    simp [S]
  rw [E,stageLaw,Measure.add_apply]
  simp [Measure.smul_apply,Measure.prod_prod,S,iid_never_stop_zero I i _ p hp hP]

theorem stage_atom_mass_split (I : Instance N q) (i : Fin N) (S : Set (ℕ → I.α i))
    (hS : MeasurableSet S) :
    stageLaw I i ((Set.univ : Set Bool) ×ˢ S) =
      stageLaw I i (({true} : Set Bool) ×ˢ S) + stageLaw I i (({false} : Set Bool) ×ˢ S) := by
  have E : ((Set.univ : Set Bool) ×ˢ S) = (({true} : Set Bool) ×ˢ S) ∪ (({false} : Set Bool) ×ˢ S) := by
    ext w
    rcases w with ⟨b,w⟩
    cases b <;> simp
  rw [E]
  apply measure_union
  · exact Set.disjoint_left.mpr (fun w h h' => by
      have A : w.1 = true := h.1
      have B : w.1 = false := h'.1
      simp [A] at B)
  · exact (measurableSet_singleton _).prod hS

theorem sprt_bayes_error (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    stageLaw I i {w | decisionOf (sprtRule I i p) w.2 ≠ some w.1} ≤ ENNReal.ofReal p := by
  let rule := sprtRule I i p
  letI : Countable (StopWords rule) := by unfold StopWords; infer_instance
  let μ := stageLaw I i
  let A (ys : StopWords rule) := (Set.univ : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  let B (ys : StopWords rule) := ({!ys.winner} : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  let S : Set (Bool × (ℕ → I.α i)) := {w | stopTime rule w.2 = ⊤}
  have hA (ys : StopWords rule) : MeasurableSet (A ys) :=
    MeasurableSet.univ.prod (prefixFiber_meas ys.rep ys.val.length)
  have hB (ys : StopWords rule) : MeasurableSet (B ys) :=
    (measurableSet_singleton _).prod (prefixFiber_meas ys.rep ys.val.length)
  have dA : Pairwise (Disjoint on A) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun w ha hb => Set.disjoint_left.mp (words_fiber_pairwise rule hab) ha.2 hb.2)
  have dB : Pairwise (Disjoint on B) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun w ha hb => Set.disjoint_left.mp (words_fiber_pairwise rule hab) ha.2 hb.2)
  have C : {w | decisionOf rule w.2 ≠ some w.1} ⊆ S ∪ ⋃ ys, B ys := by
    intro w h
    by_cases ht : stopTime rule w.2 = ⊤
    · exact Or.inl ht
    · obtain ⟨ys,hys⟩ := leaf_of_finite_stop rule w.2 ht
      have E := first_stop_prefix_decision rule ys.rep w.2 ys.val.length ys.winner
        ys.rep_spec.2.1 ys.rep_spec.2.2 hys
      have N : w.1 ≠ ys.winner := by intro he; exact h (E.trans (congrArg some he).symm)
      have J : w.1 = !ys.winner := by
        revert N
        cases hw : w.1 <;> cases hx : ys.winner <;> decide
      exact Or.inr (mem_iUnion.mpr ⟨ys,⟨J,hys⟩⟩)
  have W (ys : StopWords rule) : μ (B ys) ≤ ENNReal.ofReal p * μ (A ys) := by
    change μ (B ys) ≤ ENNReal.ofReal p * μ ((Set.univ : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length)
    rw [stage_atom_mass_split I i _ (prefixFiber_meas ys.rep ys.val.length)]
    exact sprt_wrong_atom_le I i p hp.le ys.rep ys.val.length ys.winner ys.rep_spec.2.1
  refine (measure_mono C).trans ((measure_union_le _ _).trans ?_)
  rw [stage_never_stop_zero I i p hp hP,zero_add,measure_iUnion dB hB]
  calc
    _ ≤ ∑' ys, ENNReal.ofReal p * μ (A ys) := ENNReal.tsum_le_tsum W
    _ = ENNReal.ofReal p * μ (⋃ ys, A ys) := by rw [measure_iUnion dA hA,ENNReal.tsum_mul_left]
    _ ≤ _ := by
      have H : μ (⋃ ys, A ys) ≤ 1 := (measure_mono (subset_univ _)).trans (by simp [μ])
      simpa only [mul_one] using mul_le_mul_right H (ENNReal.ofReal p)

end ReferenceCostPK
end CausalFailureRank
end

section
open MeasureTheory CausalFailureRank
open scoped ENNReal BigOperators
set_option autoImplicit false
variable {N q : ℕ}
theorem reference_sprt_verified (I : Instance N q) (i : Fin N) :
    ∃ K : ℝ, ∀ p : ℝ, 0 < p → p ≤ 1 →
      stageLaw I i {x | decisionOf (sprtRule I i p) x.2 ≠ some x.1} ≤ ENNReal.ofReal p ∧
      ∀ x : Bool,
        ∫⁻ tape, ENNReal.ofReal (I.c i) * ((stopTime (sprtRule I i p) tape : ℕ∞) : ENNReal)
            ∂(iidLaw I i x) ≤
          ENNReal.ofReal (I.c i / D I i x * (Real.log (1 / p) + K)) := by
  let K := maxIncrement I i + ∑ b : Bool, |logOdds I i b []|
  refine ⟨K,fun p hp hP => ⟨sprt_bayes_error I i p hp hP,?_⟩⟩
  intro x
  rw [lintegral_const_mul _ (sprt_stop_meas I i p)]
  refine (mul_le_mul_right (iid_stop_expectation I i x p hp hP) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (I.c_pos i).le]
  congr 1
  ring
end

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem native_obs_suffix (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω ω' : Sample I)
    (he : ∀ i : Fin N, st.stage ≤ i.val → ω i = ω' i) :
    obsBillFrom I κ caps π st ω = obsBillFrom I κ caps π st ω' := by
  simp only [obsBillFrom,native_run_tape_suffix I κ caps π st ω ω' _ he]

noncomputable def refCutCostBound {I : Instance N q} (g b : ℝ≥0∞) : RefCut I → ℝ≥0∞
  | .good _ => g
  | .bad _ _ => b
  | .stuck | .abort => 0

theorem refCut_bad_selection (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (st : State I)
    (a : Bool × (ℕ → I.α i)) (j : Fin q) (t : State I)
    (he : referenceCut I sel i R r st a = .bad j t) :
    db I i R ≠ 0 ∧ sel i R = some j := by
  unfold referenceCut at he
  split at he
  · contradiction
  · split at he
    · contradiction
    · split at he
      · contradiction
      · rename_i hdb
        split at he
        · contradiction
        · rename_i j' hj
          cases he
          exact ⟨hdb,hj⟩

theorem ref_localize_observation (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (st : State I) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r) (g b : ℝ≥0∞)
    (good : let π := refAction I sel none i₀ R₀ r₀; ∀ s,
      RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) →
      (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤ g)
    (bad : let π := refAction I sel none i₀ R₀ r₀; ∀ j ∈ I.S i ∩ R, db I i R ≠ 0 → sel i R = some j → ∀ s,
      RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) →
      (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤ b) :
    (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω ∂(tapeLaw I)) ≤
      ∫⁻ a, refTestBill I i R r a + refCutCostBound g b (referenceCut I sel i R r st a)
        ∂(stageLaw I i) := by
  let π := refAction I sel none i₀ R₀ r₀
  let cut := referenceCut I sel i R r st
  let cost := obsBillFrom I .currentPay (noCaps N) π
  let cont (c : RefCut I) : Sample I → ℝ≥0∞ :=
    if c ∈ range cut then refCutObsBill I π c else fun _ => 0
  have H (a : Bool × (ℕ → I.α i)) :
      match cut a with
      | .stuck | .abort => True
      | .good t => RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r)
      | .bad j t => j ∈ I.S i ∩ R ∧
          RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) := by
    have H := referenceCut_sound I sel hsel i₀ R₀ r₀ st i R r h (referenceFillStage i a)
    dsimp only at H
    have E : referenceCut I sel i R r st (referenceFillStage i a i) = cut a := by simp [cut]
    rw [E] at H
    cases e : cut a with
    | stuck => trivial
    | abort => trivial
    | good t => rw [e] at H; exact H.1
    | bad j t => rw [e] at H; exact ⟨H.1,H.2.2.1⟩
  have hM (t : State I) : Measurable (cost t) :=
    measurable_native_obsBill I .currentPay (noCaps N) id measurable_id (fun _ => π)
      (fun _ => measurable_const) t
  unfold tapeLaw
  refine lintegral_oneCoordinate_continuation_upper (stageLaw I) i
    (cost st) (refTestBill I i R r) (fun a => refCutCostBound g b (cut a)) cut cont
    (hM st) ?_ ?_ ?_ ?_
  · intro j
    unfold cont
    split
    · cases j
      · exact measurable_const
      · exact measurable_const
      · exact hM _
      · exact hM _
    · exact measurable_const
  · intro c ω ω' hω
    unfold cont
    split
    next hc =>
      obtain ⟨a,ha⟩ := hc
      have hh := H a
      rw [ha] at hh
      cases c with
      | stuck => rfl
      | abort => rfl
      | good t =>
        have hs := hh.stage
        apply native_obs_suffix
        intro j hj
        exact hω j (by intro e; subst j; omega)
      | bad _ t =>
        have hs := hh.2.stage
        apply native_obs_suffix
        intro j hj
        exact hω j (by intro e; subst j; omega)
    next _ => rfl
  · intro ω
    unfold cont
    rw [if_pos ⟨ω i,rfl⟩]
    exact reference_observation_cut I sel hsel i₀ R₀ r₀ st i R r h ω
  · intro a
    unfold cont
    rw [if_pos ⟨a,rfl⟩]
    have hh := H a
    cases e : cut a with
    | stuck => simp [refCutObsBill,refCutCostBound]
    | abort => simp [refCutObsBill,refCutCostBound]
    | good t => rw [e] at hh; exact good t hh
    | bad j t =>
      rw [e] at hh
      have Hs := refCut_bad_selection I sel i R r st a j t e
      exact bad j hh.1 Hs.1 Hs.2 t hh.2

theorem ref_observation_stage_recurrence (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (st : State I) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (hr : 0 < r) (hr' : r ≤ 1/4) (hrank : rank I i.val R ≠ ⊤)
    (g b : ℝ≥0∞)
    (good : let π := refAction I sel none i₀ R₀ r₀; ∀ s,
      RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) →
      (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤ g)
    (bad : let π := refAction I sel none i₀ R₀ r₀; ∀ j ∈ I.S i ∩ R, db I i R ≠ 0 → sel i R = some j → ∀ s,
      RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) →
      (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤ b) :
    (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω ∂(tapeLaw I)) ≤
      (∫⁻ a, refTestBill I i R r a ∂(stageLaw I i)) + g +
        b * ENNReal.ofReal (target I i R r) := by
  let p := target I i R r
  let rule := controllerTest I i R r
  let err : Set (Bool × (ℕ → I.α i)) := {a | decisionOf rule a.2 ≠ some a.1}
  have rule_eq : rule = sprtRule I i p := by
    funext l
    exact if_neg hrank
  obtain ⟨hp,hp'⟩ := target_pos_le_quarter I i R r hr hr'
  obtain ⟨K,hK⟩ := reference_sprt_verified I i
  have H := hK p hp (hp'.trans (by norm_num))
  have hErr : (stageLaw I i) err ≤ ENNReal.ofReal p := by
    change (stageLaw I i) {a | decisionOf rule a.2 ≠ some a.1} ≤ _
    rw [rule_eq]
    exact H.1
  have hMeas : MeasurableSet err := measurableSet_stage_error I i rule
  have hTest : Measurable (refTestBill I i R r) := by
    change Measurable (fun a : Bool × (ℕ → I.α i) =>
      ENNReal.ofReal (I.c i) * (stopTime rule a.2 : ℝ≥0∞))
    rw [rule_eq]
    exact measurable_const.mul ((sprt_stop_meas I i p).comp measurable_snd)
  apply (ref_localize_observation I sel hsel i₀ R₀ r₀ st i R r h g b good bad).trans
  calc
    _ ≤ ∫⁻ a, refTestBill I i R r a + (g + err.indicator (fun _ => b) a) ∂(stageLaw I i) := by
      apply lintegral_mono
      intro a
      apply add_le_add (le_refl _)
      change refCutCostBound g b (referenceCut I sel i R r st a) ≤ g + err.indicator (fun _ => b) a
      cases he : localChoice rule a.2 with
      | none =>
        have H : localChoice (controllerTest I i R r) a.2 = none := he
        rw [referenceCut,H]
        exact zero_le
      | some nb =>
        obtain ⟨n,x⟩ := nb
        have E : decisionOf rule a.2 = some x := by rw [← localChoice_snd,he]; rfl
        have H : localChoice (controllerTest I i R r) a.2 = some (n,x) := he
        rw [referenceCut,H]
        dsimp only
        by_cases hx : x = a.1
        · have hnot : a ∉ err := by simp [err,E,hx]
          simp [hx,refCutCostBound,indicator_of_notMem hnot]
        · have he' : a ∈ err := by simp [err,E,hx]
          rw [if_neg hx,indicator_of_mem he']
          split
          · exact zero_le
          · cases sel i R <;> dsimp only [refCutCostBound] <;> first | exact zero_le | exact le_add_of_nonneg_left zero_le
    _ = (∫⁻ a, refTestBill I i R r a ∂(stageLaw I i)) + (g + b*(stageLaw I i) err) := by
      rw [lintegral_add_left hTest,lintegral_add_left measurable_const,lintegral_const,measure_univ,
        mul_one,lintegral_indicator_const hMeas]
    _ ≤ _ := by
      rw [← add_assoc]
      exact add_le_add (le_refl _) (mul_le_mul_right hErr _)

end ReferenceCostPK
end CausalFailureRank

end

section

open scoped BigOperators
open Set
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK

theorem finite_log_sum_lower {α : Type*} (S : Finset α) (a b : α → ℝ)
    (hS : S.Nonempty) (ha : ∀ i ∈ S, 0 < a i) (hb : ∀ i ∈ S, 0 < b i) :
    (∑ i ∈ S,a i) * Real.log ((∑ i ∈ S,a i) / (∑ i ∈ S,b i)) ≤
      ∑ i ∈ S, a i * Real.log (a i / b i) := by
  let A := ∑ i ∈ S,a i
  let B := ∑ i ∈ S,b i
  have hA : 0 < A := Finset.sum_pos ha hS
  have hB : 0 < B := Finset.sum_pos hb hS
  have one (i) (hi : i ∈ S) :
      a i * Real.log (A/B) + (a i - (A/B) * b i) ≤ a i * Real.log (a i / b i) := by
    have H := Real.log_le_sub_one_of_pos
      (div_pos (div_pos hA hB) (div_pos (ha i hi) (hb i hi)))
    rw [Real.log_div (div_ne_zero hA.ne' hB.ne') (div_ne_zero (ha i hi).ne' (hb i hi).ne')] at H
    have E : a i * ((A/B)/(a i/b i) - 1) = (A/B) * b i - a i := by
      field_simp [(ha i hi).ne',(hb i hi).ne',hB.ne']
      <;> ring
    have L := mul_le_mul_of_nonneg_left H (ha i hi).le
    rw [E,mul_sub] at L
    linarith
  have H := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at H
  change A * Real.log (A/B) + (A - A/B * B) ≤ _ at H
  rw [div_mul_cancel₀ _ hB.ne',sub_self,add_zero] at H
  exact H

theorem bernoulli_pinsker (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    2 * (a-b)^2 ≤ a * Real.log (a/b) + (1-a) * Real.log ((1-a)/(1-b)) := by
  let f (x : ℝ) := a * (Real.log a - Real.log x) +
    (1-a) * (Real.log (1-a) - Real.log (1-x)) - 2*(a-x)^2
  have H (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      HasDerivAt f ((x-a) * ((x*(1-x))⁻¹ - 4)) x := by
    have h₁ := (hasDerivAt_id x).log hx.ne'
    have h₂ := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
      (sub_ne_zero.mpr hx'.ne')
    have h₃ := (((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 2).const_mul 2
    have L := ((hasDerivAt_const x (Real.log a)).sub h₁).const_mul a
    have R := ((hasDerivAt_const x (Real.log (1-a))).sub h₂).const_mul (1-a)
    convert ((L.add R).sub h₃) using 1
    all_goals first | rfl | (dsimp; field_simp [hx.ne',sub_ne_zero.mpr hx'.ne'] <;> ring)
  have coef_nonneg (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      0 ≤ (x*(1-x))⁻¹ - 4 := by
    have hp : 0 < x*(1-x) := mul_pos hx (sub_pos.mpr hx')
    rw [sub_nonneg,← one_div,le_div_iff₀ hp]
    nlinarith [sq_nonneg (x - 1/2)]
  have C : f a = 0 := by simp [f]
  have F : 0 ≤ f b := by
    by_cases hab : a ≤ b
    · have hcont : ContinuousOn f (Icc a b) := fun x hx =>
        (H x (ha.trans_le hx.1) (hx.2.trans_lt hb')).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun x hx =>
        let h := interior_subset hx
        (H x (ha.trans_le h.1) (h.2.trans_lt hb')).differentiableAt.differentiableWithinAt
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff (by
        intro x hx
        have h : x ∈ Icc a b := interior_subset hx
        have hp := ha.trans_le h.1
        have hp' := h.2.trans_lt hb'
        rw [(H x hp hp').deriv]
        exact mul_nonneg (sub_nonneg.mpr h.1) (coef_nonneg x hp hp'))
      exact C ▸ hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    · have hba := le_of_lt (lt_of_not_ge hab)
      have hcont : ContinuousOn f (Icc b a) := fun x hx =>
        (H x (hb.trans_le hx.1) (hx.2.trans_lt ha')).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (interior (Icc b a)) := fun x hx =>
        let h := interior_subset hx
        (H x (hb.trans_le h.1) (h.2.trans_lt ha')).differentiableAt.differentiableWithinAt
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc b a) hcont hdiff (by
        intro x hx
        have h : x ∈ Icc b a := interior_subset hx
        have hp := hb.trans_le h.1
        have hp' := h.2.trans_lt ha'
        rw [(H x hp hp').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (coef_nonneg x hp hp'))
      exact C ▸ hanti ⟨le_rfl,hba⟩ ⟨hba,le_rfl⟩ hba
  unfold f at F
  rw [Real.log_div ha.ne' hb.ne', Real.log_div (sub_ne_zero.mpr ha'.ne') (sub_ne_zero.mpr hb'.ne')]
  linarith

end ReferenceCostPK
end CausalFailureRank

end

section

open scoped ENNReal Classical BigOperators
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK

theorem finite_pinsker_positive {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1) (hne : a ≠ b) :
    0 < (1/2) * ∑ i, |a i - b i| ∧
    2 * ((1/2) * ∑ i, |a i - b i|)^2 ≤ ∑ i, a i * Real.log (a i / b i) := by
  let S := Finset.univ.filter fun i => b i < a i
  let T := Finset.univ.filter fun i => ¬ b i < a i
  let A := ∑ i ∈ S, a i
  let B := ∑ i ∈ S, b i
  have E (f : α → ℝ) : (∑ i ∈ S, f i) + (∑ i ∈ T, f i) = ∑ i, f i := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α => b i < a i) f
  have P (i) : i ∈ S ↔ b i < a i := by simp [S]
  have Q (i) : i ∈ T ↔ a i ≤ b i := by simp [T,not_lt]
  have hS : S.Nonempty := by
    by_contra hn
    have H (i) : a i ≤ b i := le_of_not_gt (fun hi => hn ⟨i,(P i).mpr hi⟩)
    have hstrict : ∃ i, a i < b i := by
      by_contra h'
      exact hne (funext fun i => (H i).antisymm (le_of_not_gt fun h => h' ⟨i,h⟩))
    obtain ⟨i,hi⟩ := hstrict
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => H j) ⟨i,Finset.mem_univ _,hi⟩
    rw [ha1,hb1] at hh
    exact (lt_irrefl _ hh)
  have hT : T.Nonempty := by
    by_contra hn
    have H (i) : b i < a i := lt_of_not_ge (fun hi => hn ⟨i,(Q i).mpr hi⟩)
    obtain ⟨i,hi⟩ := hS
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (H j).le) ⟨i,Finset.mem_univ _,H i⟩
    rw [ha1,hb1] at hh
    exact (lt_irrefl _ hh)
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) hS
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) hS
  have Ea : (∑ i ∈ T, a i) = 1 - A := by have H := E a; rw [ha1] at H; simpa [A] using eq_sub_of_add_eq' H
  have Eb : (∑ i ∈ T, b i) = 1 - B := by have H := E b; rw [hb1] at H; simpa [B] using eq_sub_of_add_eq' H
  have hA' : A < 1 := by
    have H := Finset.sum_pos (fun i (_ : i ∈ T) => ha i) hT
    linarith
  have hB' : B < 1 := by
    have H := Finset.sum_pos (fun i (_ : i ∈ T) => hb i) hT
    linarith
  have Habs : (1/2) * ∑ i, |a i - b i| = A - B := by
    rw [← E (fun i => |a i - b i|)]
    have HS : (∑ i ∈ S, |a i-b i|) = A-B := by
      change _ = (∑ i ∈ S, a i)-(∑ i ∈ S, b i)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (P i |>.mp hi).le)
    have HT : (∑ i ∈ T, |a i-b i|) = A-B := by
      calc
        _ = ∑ i ∈ T, (b i - a i) := Finset.sum_congr rfl fun i hi => by
          rw [abs_of_nonpos (sub_nonpos.mpr ((Q i).mp hi)),neg_sub]
        _ = A-B := by rw [Finset.sum_sub_distrib,Ea,Eb]; ring
    rw [HS,HT]
    ring
  rw [Habs]
  constructor
  · have H := Finset.sum_pos (fun i (hi : i ∈ S) => sub_pos.mpr ((P i).mp hi)) hS
    rwa [Finset.sum_sub_distrib] at H
  · have h₁ := finite_log_sum_lower S a b hS (fun i _ => ha i) (fun i _ => hb i)
    have h₂ := finite_log_sum_lower T a b hT (fun i _ => ha i) (fun i _ => hb i)
    rw [Ea,Eb] at h₂
    change A * Real.log (A/B) ≤ _ at h₁
    exact (bernoulli_pinsker A B hA hA' hB hB').trans
      ((add_le_add h₁ h₂).trans_eq (E (fun i => a i * Real.log (a i/b i))))

theorem pmf_toReal_sum {α : Type*} [Fintype α] (p : PMF α) :
    (∑ i, (p i).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i)]
  have E : (∑ i, p i) = 1 := (tsum_fintype (f := fun i : α => p i)).symm.trans p.tsum_coe
  rw [E,ENNReal.toReal_one]

theorem dLow_pos_le_dmin {N q : ℕ} (I : Instance N q) (i : Fin N) :
    0 < dLow I i ∧ dLow I i ≤ dmin I i := by
  let a (y : I.α i) := (I.P i false y).toReal
  let b (y : I.α i) := (I.P i true y).toReal
  have ha (j) : 0 < a j := ENNReal.toReal_pos (I.P_support i false j) ((I.P i false).apply_ne_top j)
  have hb (j) : 0 < b j := ENNReal.toReal_pos (I.P_support i true j) ((I.P i true).apply_ne_top j)
  have ha' : ∑ j, a j = 1 := pmf_toReal_sum (I.P i false)
  have hb' : ∑ j, b j = 1 := pmf_toReal_sum (I.P i true)
  have e : a ≠ b := by
    intro he
    apply I.P_ne i
    ext j
    have H := congrFun he j
    change (I.P i false j).toReal = (I.P i true j).toReal at H
    rw [← ENNReal.ofReal_toReal ((I.P i false).apply_ne_top j),
      ← ENNReal.ofReal_toReal ((I.P i true).apply_ne_top j),H]
  obtain ⟨hp,hf⟩ := finite_pinsker_positive a b ha hb ha' hb' e
  have ht := (finite_pinsker_positive b a hb ha hb' ha' e.symm).2
  simp_rw [abs_sub_comm (b _) (a _)] at ht
  change 0 < 2 * ((1/2) * ∑ j, |a j - b j|)^2 ∧
    2 * ((1/2) * ∑ j, |a j - b j|)^2 ≤ min _ _
  exact ⟨mul_pos (by norm_num) (sq_pos_of_pos hp),le_min hf ht⟩

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem causal_D_pos (I : Instance N q) (i : Fin N) (x : Bool) : 0 < D I i x := by
  obtain ⟨hl,hd⟩ := dLow_pos_le_dmin I i
  exact (hl.trans_le hd).trans_le (by cases x; exact min_le_left _ _; exact min_le_right _ _)

theorem causal_A_pos (I : Instance N q) (i : Fin N) : 0 < A I i := by
  unfold A
  exact mul_pos (I.c_pos i) (add_pos (div_pos (I.prior_pos i) (causal_D_pos I i true))
    (div_pos (sub_pos.mpr (I.prior_lt_one i)) (causal_D_pos I i false)))

theorem stageLaw_integral_snd (I : Instance N q) (i : Fin N) (f : (ℕ → I.α i) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ a, f a.2 ∂(stageLaw I i)) =
      ENNReal.ofReal (I.prior i) * (∫⁻ tape, f tape ∂(iidLaw I i true)) +
      ENNReal.ofReal (1-I.prior i) * (∫⁻ tape, f tape ∂(iidLaw I i false)) := by
  have B (b : Bool) : (∫⁻ a : Bool × (ℕ → I.α i), f a.2 ∂((Measure.dirac b).prod (iidLaw I i b))) =
      ∫⁻ tape, f tape ∂(iidLaw I i b) := by
    rw [lintegral_prod (fun a : Bool × (ℕ → I.α i) => f a.2) (hf.comp measurable_snd).aemeasurable]
    simp
  simp only [stageLaw,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,B]

theorem reference_local_cost_bound (I : Instance N q) (i : Fin N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      (∫⁻ a, ENNReal.ofReal (I.c i) * (stopTime (sprtRule I i p) a.2 : ℝ≥0∞) ∂(stageLaw I i)) ≤
        ENNReal.ofReal (A I i * (Real.log (1/p) + K)) := by
  obtain ⟨K,hK⟩ := reference_sprt_verified I i
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro p hp hp'
  let L := Real.log (1/p) + max K 0
  have hL : 0 ≤ L := by
    have H := Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa using hp'))
    exact add_nonneg H (le_max_right _ _)
  let f (t : ℕ → I.α i) := ENNReal.ofReal (I.c i) * (stopTime (sprtRule I i p) t : ℝ≥0∞)
  have HI (x : Bool) : (∫⁻ t, f t ∂(iidLaw I i x)) ≤ ENNReal.ofReal (I.c i / D I i x * L) := by
    refine ((hK p hp hp').2 x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (le_max_left _ _))
      (div_nonneg (I.c_pos i).le (causal_D_pos I i x).le)
  change (∫⁻ a, f a.2 ∂(stageLaw I i)) ≤ ENNReal.ofReal (A I i * L)
  rw [stageLaw_integral_snd I i f (measurable_const.mul (sprt_stop_meas I i p))]
  refine (add_le_add (mul_le_mul_right (HI true) _) (mul_le_mul_right (HI false) _)).trans_eq ?_
  have hA := I.prior_pos i
  have hB := sub_pos.mpr (I.prior_lt_one i)
  rw [← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_mul hB.le,
    ← ENNReal.ofReal_add
      (mul_nonneg hA.le (mul_nonneg (div_nonneg (I.c_pos i).le (causal_D_pos I i true).le) hL))
      (mul_nonneg hB.le (mul_nonneg (div_nonneg (I.c_pos i).le (causal_D_pos I i false).le) hL))]
  congr 1
  unfold A
  ring

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

def futureNormalCalls (I : Instance N q) (i : ℕ) : ℕ :=
  ∑ j : Fin N, if i ≤ j.val then I.normalCalls j else 0

def remainingWithCorrections (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) : ℕ :=
  futureNormalCalls I i + min (N-i) R.card

theorem futureNormalCalls_step (I : Instance N q) (i : Fin N) :
    futureNormalCalls I i.val = I.normalCalls i + futureNormalCalls I (i.val+1) := by
  unfold futureNormalCalls
  have E (j : Fin N) :
      (if i.val ≤ j.val then I.normalCalls j else 0) =
        (if j = i then I.normalCalls i else 0) +
        (if i.val+1 ≤ j.val then I.normalCalls j else 0) := by
    by_cases h : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
      by_cases hl : i.val ≤ j.val
      · simp [h,hl,show i.val+1 ≤ j.val by omega]
      · simp [h,hl,show ¬ i.val+1 ≤ j.val by omega]
  simp_rw [E,Finset.sum_add_distrib]
  simp

theorem blind_normal_fits (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (caps : Caps N) (calls : ℕ)
    (h : ((calls + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithCorrections
  rw [futureNormalCalls_step]
  omega

theorem blind_correction_fits (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (j : Fin q) (hj : j ∈ R) (caps : Caps N) (calls : ℕ)
    (h : ((calls + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + I.normalCalls i + 1 : ℕ) : ℕ∞) ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithCorrections
  rw [futureNormalCalls_step]
  have hR : 0 < R.card := Finset.card_pos.mpr ⟨j,hj⟩
  have hn := i.isLt
  omega

theorem blind_good_budget (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (caps : Caps N) (calls : ℕ)
    (h : ((calls + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + I.normalCalls i + remainingWithCorrections I (i.val+1) R : ℕ) : ℕ∞) ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithCorrections
  rw [futureNormalCalls_step]
  omega

theorem blind_bad_budget (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (j : Fin q) (hj : j ∈ R) (caps : Caps N) (calls : ℕ)
    (h : ((calls + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + I.normalCalls i + 1 + remainingWithCorrections I (i.val+1) (R.erase j) : ℕ) : ℕ∞)
      ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithCorrections
  rw [futureNormalCalls_step]
  have hR := Finset.card_erase_add_one hj
  have hn := i.isLt
  omega

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem reviewed_write_step_capped (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b : Bool) (caps : Caps N)
    (hcap : ((st.calls+ys.length+I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H)
    (hb : controllerTest I i R r ys = some b) :
    let u := reviewedState st i ys
    step I .currentPay caps ω u (refAction I sel none i₀ R₀ r₀ u.history) =
      if b = (ω i).1 then (writtenReport i u b (ω i).1).advance
      else wrongWritten i u b (ω i).1 := by
  let u := reviewedState st i ys
  have H := refAction_on_reviewedState I sel i₀ R₀ r₀ st i R r h ys
  rw [hb] at H
  dsimp only at H
  change step I .currentPay caps ω u (refAction I sel none i₀ R₀ r₀ u.history) = _
  rw [H,step,if_neg (show ¬u.halted = true by simp [u,reviewedState,h.openRun])]
  dsimp only
  rw [atStage_same u i h.stage, if_pos (show u.phase = .reviewing ∧
    ((u.calls + I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H from ⟨h.phase,hcap⟩)]
  rfl

theorem ref_wrong_commit_step_capped (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b x : Bool) (hw : b ≠ x) (caps : Caps N)
    (hcap : ((st.calls+ys.length+I.normalCalls i+1 : ℕ) : ℕ∞) ≤ caps.H)
    (j : Fin q) (hd : db I i R ≠ 0) (hj : sel i R = some j) (hcompat : j ∈ I.S i ∩ R) :
    let v := wrongWritten i (reviewedState st i ys) b x
    step I .currentPay caps ω v (refAction I sel none i₀ R₀ r₀ v.history) = commitPaid i v j := by
  let v := wrongWritten i (reviewedState st i ys) b x
  have HA := refAction_on_wrongWritten I sel i₀ R₀ r₀ st i R r h ys b x hw
  rw [if_neg hd,hj] at HA
  change step I .currentPay caps ω v (refAction I sel none i₀ R₀ r₀ v.history) = _
  rw [show refAction I sel none i₀ R₀ r₀ v.history = .commit j from HA]
  unfold step
  rw [if_neg (show ¬ v.halted = true by simp [v,wrongWritten,writtenReport,reviewedState,h.openRun])]
  dsimp only
  rw [atStage_same v i h.stage]
  obtain ⟨hit,hR⟩ := Finset.mem_inter.mp hcompat
  have HE : v.phase = .allocating ∧ j ∈ I.S i ∧ j ∈ v.unused :=
    ⟨rfl,hit,by change j ∈ st.unused; rwa [h.unused]⟩
  rw [if_pos HE]
  have HT : ((v.calls+1 : ℕ) : ℕ∞) ≤ caps.H := hcap
  rw [if_pos HT]
  simp [commitPaid,List.append_assoc]
  rfl

end ReferenceCostPK
end CausalFailureRank

end

section

section
open Set
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

def errSet (e : ℕ → Bool) (i : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N => i ≤ j.val ∧ e j.val = true

theorem errSet_mem (e : ℕ → Bool) (i : ℕ) (j : Fin N) :
    j ∈ errSet (N:=N) e i ↔ i ≤ j.val ∧ e j.val = true := by simp [errSet]

theorem errSet_step (e : ℕ → Bool) (i : Fin N) :
    errSet e i.val = if e i.val then insert i (errSet e (i.val+1)) else errSet e (i.val+1) := by
  ext j
  by_cases h : e i.val = true
  · rw [if_pos h,Finset.mem_insert,errSet_mem,errSet_mem]
    by_cases hj : j.val = i.val
    · have E : j = i := Fin.ext hj
      subst j
      simp [h]
    · have E : j ≠ i := fun E => hj (congrArg Fin.val E)
      have HH : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      simp only [E,false_or,HH]
  · rw [if_neg h,errSet_mem,errSet_mem]
    by_cases hj : j.val = i.val
    · simp [hj,h]
    · have HH : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      rw [HH]

theorem errSet_card_step (e : ℕ → Bool) (i : Fin N) :
    (errSet (N:=N) e i.val).card = (errSet (N:=N) e (i.val+1)).card + if e i.val then 1 else 0 := by
  rw [errSet_step]
  split <;> rename_i H
  · rw [Finset.card_insert_of_notMem]
    simp [errSet_mem]
  · simp

theorem declPrefix_here (e : ℕ → Bool) (i : ℕ) : declPrefix e i i = [e i] := by
  simp [declPrefix,List.range_succ_eq_map]

theorem declPrefix_step (e : ℕ → Bool) (i j : ℕ) (h : i+1 ≤ j) :
    declPrefix e i j = e i :: declPrefix e (i+1) j := by
  have E : j-i+1 = (j-(i+1)+1)+1 := by omega
  rw [declPrefix,E,List.range_succ_eq_map,List.map_cons,List.map_map]
  unfold declPrefix
  simp only [Nat.add_zero]
  congr 1
  apply List.map_inj_left.mpr
  intro t _
  apply congrArg e
  omega

theorem change_bit_after {e : ℕ → Bool} (i : ℕ) (b : Bool) (j : ℕ) (h : i+1 ≤ j) :
    Function.update e i b j = e j := Function.update_of_ne (by omega) _ _

theorem current_bit (e : ℕ → Bool) (i : ℕ) (b : Bool) :
    Function.update e i b i = b := Function.update_self i b e

theorem updated_suffix_err (e : ℕ → Bool) (i : ℕ) (b : Bool) :
    errSet (N:=N) (Function.update e i b) (i+1) = errSet e (i+1) := by
  ext j
  simp only [errSet_mem]
  constructor <;> rintro ⟨H,E⟩ <;> exact ⟨H,by simpa only [change_bit_after i b _ H] using E⟩

theorem updated_suffix_prefix (e : ℕ → Bool) (i j : ℕ) (b : Bool) :
    declPrefix (Function.update e i b) (i+1) j = declPrefix e (i+1) j := by
  unfold declPrefix
  apply List.map_inj_left.mpr
  intro t _
  exact change_bit_after i b _ (by omega)

theorem handles_rec_mono (S : Fin N → Finset (Fin q)) (i : ℕ) {R R' : Finset (Fin q)}
    (hr : R ⊆ R') {k k' : ℕ} (hk : k' ≤ k) :
    Handles S i R k → Handles S i R' k' := by
  rintro ⟨σ,H⟩
  refine ⟨σ,fun e he j hj hj' => ?_⟩
  obtain ⟨r,h1,h2,h3,h4⟩ := H e (he.trans hk) j hj hj'
  exact ⟨r,h1,h2,hr h3,h4⟩

theorem handles_zero (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) :
    Handles S i R 0 := by
  refine ⟨fun _ => none,fun e he j hj hj' => ?_⟩
  have h0 : (errSet (N:=N) e i).card = 0 := Nat.eq_zero_of_le_zero he
  have H := (Finset.card_eq_zero.mp h0)
  have ht := (errSet_mem e i j).mpr ⟨hj,hj'⟩
  rw [H] at ht
  simpa using ht

theorem handles_past (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (k : ℕ)
    (hi : N ≤ i) : Handles S i R k := by
  refine ⟨fun _ => none,fun e he j hj hj' => ?_⟩
  omega

end ReferenceCostPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem changed_prefix_prepends (e : ℕ → Bool) (i j : ℕ) (b : Bool) (h : i+1 ≤ j) :
    declPrefix (Function.update e i b) i j = b :: declPrefix e (i+1) j := by
  rw [declPrefix_step _ _ _ h,updated_suffix_prefix,current_bit]

theorem one_error_now (i : Fin N) :
    (errSet (N:=N) (fun j => decide (j = i.val)) i.val).card = 1 := by
  have E : errSet (N:=N) (fun j => decide (j = i.val)) i.val = {i} := by
    ext j
    simp only [errSet_mem,decide_eq_true_eq,Finset.mem_singleton]
    constructor
    · exact fun h => Fin.ext h.2
    · rintro rfl
      simp
  rw [E,Finset.card_singleton]

theorem handles_step_skip (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R k → Handles S (i.val+1) R k := by
  rintro ⟨σ,H⟩
  refine ⟨fun ys => σ (false::ys),fun e he j hj hj' => ?_⟩
  change (errSet (N:=N) e (i.val+1)).card ≤ k at he
  let f := Function.update e i.val false
  have Hf : (errSet (N:=N) f i.val).card ≤ k := by
    dsimp only [f]
    rw [errSet_card_step _ i,updated_suffix_err,current_bit]
    simpa using he
  have F : f j.val = true := (change_bit_after i.val false j.val hj).trans hj'
  obtain ⟨r,h1,h2,h3,h4⟩ := H f Hf j (by omega) F
  refine ⟨r,?_,h2,h3,fun j' hj1 hj2 hj3 => ?_⟩
  · change σ (false :: declPrefix e (i.val+1) j.val) = some r
    rw [← changed_prefix_prepends e i.val j.val false hj]
    exact h1
  · change σ (false :: declPrefix e (i.val+1) j'.val) ≠ some r
    rw [← changed_prefix_prepends e i.val j'.val false hj1]
    exact h4 j' (by omega) hj2 ((change_bit_after i.val false j'.val hj1).trans hj3)

theorem handles_step_use (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R (k+1) →
      ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k := by
  rintro ⟨σ,H⟩
  let now (j : ℕ) := decide (j = i.val)
  have hc : (errSet (N:=N) now i.val).card ≤ k+1 := by rw [one_error_now i]; omega
  obtain ⟨r,hr,hSi,hRi,_⟩ := H now hc i le_rfl (by simp [now])
  have hr' : σ [true] = some r := by simpa [declPrefix_here,now] using hr
  refine ⟨r,Finset.mem_inter.mpr ⟨hSi,hRi⟩,fun ys => σ (true::ys),fun e he j hj hj' => ?_⟩
  change (errSet (N:=N) e (i.val+1)).card ≤ k at he
  let f := Function.update e i.val true
  have Hf : (errSet (N:=N) f i.val).card ≤ k+1 := by
    dsimp only [f]
    rw [errSet_card_step _ i,updated_suffix_err,current_bit]
    simpa using Nat.add_le_add_right he 1
  have F : f j.val = true := (change_bit_after i.val true j.val hj).trans hj'
  obtain ⟨s,h1,h2,h3,h4⟩ := H f Hf j (by omega) F
  have HC : σ (declPrefix f i.val i.val) = some r := by
    simpa only [f,declPrefix_here,current_bit] using hr'
  have hb : s ≠ r := by
    intro ht
    exact h4 i le_rfl (by omega) (current_bit _ _ _) (HC.trans (congrArg some ht).symm)
  refine ⟨s,?_,h2,Finset.mem_erase.mpr ⟨hb,h3⟩,fun j' hj1 hj2 hj3 => ?_⟩
  · change σ (true :: declPrefix e (i.val+1) j.val) = some s
    rw [← changed_prefix_prepends e i.val j.val true hj]
    exact h1
  · change σ (true :: declPrefix e (i.val+1) j'.val) ≠ some s
    rw [← changed_prefix_prepends e i.val j'.val true hj1]
    exact h4 j' (by omega) hj2 ((change_bit_after i.val true j'.val hj1).trans hj3)

end ReferenceCostPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem declPrefix_ne_nil (e : ℕ → Bool) (i j : ℕ) : declPrefix e i j ≠ [] := by
  intro h
  have H := congrArg List.length h
  simpa [declPrefix] using H

def combineAllocator {q : ℕ} (a b : List Bool → Option (Fin q)) (r : Fin q) : List Bool → Option (Fin q)
  | [] => none
  | false::ys => a ys
  | true::ys => if ys = [] then some r else b ys

theorem handles_step_join (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ)
    (h0 : Handles S (i.val+1) R (k+1)) (h1 : ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k) :
    Handles S i.val R (k+1) := by
  obtain ⟨σ0,H0⟩ := h0
  obtain ⟨r,hr,σ1,H1⟩ := h1
  obtain ⟨hrS,hrR⟩ := Finset.mem_inter.mp hr
  let σ := combineAllocator σ0 σ1 r
  refine ⟨σ,fun e he j hj hj' => ?_⟩
  have hec := errSet_card_step e i
  have HE : (errSet (N:=N) e i.val).card ≤ k+1 := he
  rw [hec] at HE
  cases h : e i.val
  · have hb : (errSet (N:=N) e (i.val+1)).card ≤ k+1 := by simpa [h] using HE
    have HJ : i.val+1 ≤ j.val := by
      by_contra hb
      have hh : j.val = i.val := by omega
      rw [hh,h] at hj'
      contradiction
    obtain ⟨s,a,b,c,d⟩ := H0 e hb j HJ hj'
    refine ⟨s,?_,b,c,fun j' hk1 hk2 hk3 => ?_⟩
    · rw [declPrefix_step _ _ _ HJ,h]
      exact a
    · have hJ' : i.val+1 ≤ j'.val := by
        by_contra hb
        have hh : j'.val = i.val := by omega
        rw [hh,h] at hk3
        contradiction
      rw [declPrefix_step _ _ _ hJ',h]
      exact d j' hJ' hk2 hk3
  · by_cases s : j.val = i.val
    · have sa : j = i := Fin.ext s
      subst j
      refine ⟨r,?_,hrS,hrR,fun j' hk1 hk2 _ => ?_⟩
      · rw [declPrefix_here,h]
        rfl
      · omega
    · have HJ : i.val+1 ≤ j.val := by omega
      have hb : (errSet (N:=N) e (i.val+1)).card ≤ k := by
        simp only [h,if_true] at HE
        omega
      obtain ⟨s,a,b,c,d⟩ := H1 e hb j HJ hj'
      obtain ⟨hNe,hMem⟩ := Finset.mem_erase.mp c
      refine ⟨s,?_,b,hMem,fun j' hk1 hk2 hk3 => ?_⟩
      · rw [declPrefix_step _ _ _ HJ,h]
        simpa [σ,combineAllocator,declPrefix_ne_nil] using a
      · by_cases t : j'.val = i.val
        · rw [t,declPrefix_here,h]
          simp [σ,combineAllocator,hNe.symm]
        · have HJ' : i.val+1 ≤ j'.val := by omega
          rw [declPrefix_step _ _ _ HJ',h]
          simpa [σ,combineAllocator,declPrefix_ne_nil] using d j' HJ' hk2 hk3

theorem handles_step_iff (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R (k+1) ↔
      Handles S (i.val+1) R (k+1) ∧ ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k :=
  ⟨fun h => ⟨handles_step_skip S i R (k+1) h,handles_step_use S i R k h⟩,
    fun ⟨ha,hb⟩ => handles_step_join S i R k ha hb⟩

end ReferenceCostPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem rank_above_iff (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (k : ℕ) :
    (k : ℕ∞) < gameRank S i R ↔ Handles S i R k := by
  constructor
  · intro h
    by_contra hn
    have H : gameRank S i R ≤ (k:ℕ∞) :=
      (iInf_le _ k).trans (iInf_le _ hn)
    exact (not_le_of_gt h) H
  · intro H
    rw [← ENat.natCast_add_one_le_iff]
    apply le_iInf
    intro m
    apply le_iInf
    intro hn
    have lt : k < m := by
      by_contra hn'
      exact hn (handles_rec_mono S i (fun _ h => h) (le_of_not_gt hn') H)
    exact_mod_cast Nat.succ_le_iff.mpr lt

theorem gameRank_at_end (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (h : N ≤ i) :
    gameRank S i R = ⊤ := by
  apply eq_top_iff.mpr
  rw [← ENat.iSup_natCast]
  exact iSup_le (fun k => ((rank_above_iff S i R k).mpr (handles_past S i R k h)).le)

theorem enat_le_by_threshold (a b : ℕ∞) (h : ∀ k : ℕ, (k : ℕ∞) < a → (k : ℕ∞) < b) : a ≤ b := by
  by_contra hn
  have H := lt_of_not_ge hn
  have hb : b ≠ ⊤ := ne_top_of_lt H
  have E := ENat.natCast_toNat hb
  have J := h b.toNat (by simpa only [E] using H)
  exact lt_irrefl b (by simpa only [E] using J)

theorem gameRank_mono_set (S : Fin N → Finset (Fin q)) (i : ℕ) {R R' : Finset (Fin q)} (h : R ⊆ R') :
    gameRank S i R ≤ gameRank S i R' := by
  apply enat_le_by_threshold
  intro k H
  exact (rank_above_iff S i R' k).mpr (handles_rec_mono S i h le_rfl ((rank_above_iff S i R k).mp H))

theorem gameBadRank_le (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) :
    gameBadRank S i R ≤ gameRank S (i.val+1) R := by
  exact Finset.sup_le (fun r _ => gameRank_mono_set S _ (Finset.erase_subset _ _))

theorem gameRank_rec (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) :
    gameRank S i.val R = min (gameRank S (i.val+1) R) (1+gameBadRank S i R) := by
  have H (k : ℕ) : (k : ℕ∞) < gameRank S i.val R ↔
      (k : ℕ∞) < min (gameRank S (i.val+1) R) (1+gameBadRank S i R) := by
    rw [rank_above_iff,lt_min_iff,rank_above_iff]
    cases k with
    | zero =>
      have A : Handles S i.val R 0 := handles_zero S i.val R
      have B : Handles S (i.val+1) R 0 := handles_zero S (i.val+1) R
      have C : ((0:ℕ) : ℕ∞) < 1+gameBadRank S i R := lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right bot_le)
      simp [A,B,C]
    | succ k =>
      rw [handles_step_iff]
      have E : (↑(k+1) : ℕ∞) < 1+gameBadRank S i R ↔ (k : ℕ∞) < gameBadRank S i R := by
        rw [ENat.natCast_add]
        change (k:ℕ∞)+1 < 1+gameBadRank S i R ↔ _
        rw [add_comm (k:ℕ∞) 1]
        exact ENat.add_lt_add_iff_left (by simp)
      rw [E,gameBadRank,Finset.lt_sup_iff]
      simp_rw [rank_above_iff]
  exact le_antisymm (enat_le_by_threshold _ _ (fun k => (H k).mp))
    (enat_le_by_threshold _ _ (fun k => (H k).mpr))

end ReferenceCostPK
end CausalFailureRank
end

section
open CausalFailureRank
open scoped ENNReal
set_option autoImplicit false
variable {N q : ℕ}
theorem reference_rank_verified (I : Instance N q) :
    (∀ (i : ℕ) (R : Finset (Fin q)) (k : ℕ), (k : ℕ∞) < rank I i R ↔ Handles I.S i R k) ∧
    (∀ (i : ℕ) (R : Finset (Fin q)), N ≤ i → rank I i R = ⊤) ∧
    ∀ (i : Fin N) (R : Finset (Fin q)),
      rank I i.val R = min (rank I (i.val + 1) R) (1 + db I i R) ∧
      db I i R ≤ rank I (i.val + 1) R := by
  exact ⟨rank_above_iff I.S,gameRank_at_end I.S,fun i R =>
    ⟨gameRank_rec I.S i R,gameBadRank_le I.S i R⟩⟩
end

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem infinite_children (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (h : rank I i.val R = ⊤) : rank I (i.val+1) R = ⊤ ∧ db I i R = ⊤ := by
  have E := ((reference_rank_verified I).2.2 i R).1
  rw [h] at E
  have hg : rank I (i.val+1) R = ⊤ :=
    top_unique (E.symm ▸ min_le_left (rank I (i.val+1) R) (1+db I i R))
  have hb : (1 : ℕ∞)+db I i R = ⊤ :=
    top_unique (E.symm ▸ min_le_right (rank I (i.val+1) R) (1+db I i R))
  exact ⟨hg,(ENat.add_eq_top.mp hb).resolve_left (by simp)⟩

theorem reference_infinite_success (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (i : ℕ) (hi : i ≤ N) (st : State I) (R : Finset (Fin q)) (r : ℝ)
    (hs : RefGoodEntry st (initMemory i₀ R₀ r₀) i R r) (hrank : rank I i R = ⊤)
    (ω : Sample I) :
    SuccessFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω := by
  let π := refAction I sel none i₀ R₀ r₀
  by_cases hn : i < N
  · let j : Fin N := ⟨i,hn⟩
    obtain ⟨hgood,hbad⟩ := infinite_children I j R hrank
    have H := referenceCut_sound I sel hsel i₀ R₀ r₀ st j R r hs ω
    have hchoice : localChoice (controllerTest I j R r) (ω j).2 = some (0,false) := by
      have E : controllerTest I j R r = fun _ => some false := by
        funext ys
        exact if_pos (show rank I j.val R = ⊤ from hrank)
      rw [E]
      exact localChoice_some_always_false _
    unfold referenceCut at H
    rw [hchoice] at H
    dsimp only at H
    by_cases hbit : false = (ω j).1
    · simp only [if_pos hbit] at H
      obtain ⟨hE,k,hk⟩ := H
      have ih := reference_infinite_success I sel hsel i₀ R₀ r₀ (i+1) (by omega)
        _ R (goodChildRisk I j R r) hE hgood ω
      have Hs := native_success_at_cut I .currentPay (noCaps N) π st ω k
      rw [hk] at Hs
      exact Hs.mpr ih
    · have hbn : db I j R ≠ 0 := by rw [hbad]; simp
      obtain ⟨t,ht,_,_⟩ := hsel j R (db_nonzero_has_tool I j R hbn)
      simp only [if_neg hbit,if_neg hbn,ht] at H
      obtain ⟨_,hR,hE,k,hk⟩ := H
      have ih := reference_infinite_success I sel hsel i₀ R₀ r₀ (i+1) (by omega)
        _ (R.erase t) (badChildRisk I j R r) hE (hR.trans hbad) ω
      have Hs := native_success_at_cut I .currentPay (noCaps N) π st ω k
      rw [hk] at Hs
      exact Hs.mpr ih
  · exact ⟨0,hs.stage.trans (le_antisymm hi (le_of_not_gt hn)),hs.wrong⟩
termination_by N-i
decreasing_by all_goals omega

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

noncomputable def maximizingTool (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) :
    Option (Fin q) :=
  if h : ∃ j ∈ I.S i ∩ R, rank I (i.val+1) (R.erase j) = db I i R
  then some h.choose else none

theorem maximizingTool_spec (I : Instance N q) : IsBadChildSelection I (maximizingTool I) := by
  intro i R h
  obtain ⟨j,hj,hE⟩ := Finset.exists_mem_eq_sup (I.S i ∩ R) h
    (fun t => rank I (i.val+1) (R.erase t))
  have E : ∃ j ∈ I.S i ∩ R, rank I (i.val+1) (R.erase j) = db I i R := ⟨j,hj,hE.symm⟩
  refine ⟨E.choose,?_,E.choose_spec⟩
  unfold maximizingTool
  rw [dif_pos E]

def nativeObsCount {I : Instance N q} (st : State I) : ℕ := st.history.countP Event.isObs

theorem blind_reaches_without_observing (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (caps : Caps N) (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (i : ℕ) (hi : i ≤ N) (st : State I) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i R r) (hrank : rank I i R = ⊤)
    (hH : ((st.calls + remainingWithCorrections I i R : ℕ) : ℕ∞) ≤ caps.H)
    (ω : Sample I) :
    let π := refAction I sel none i₀ R₀ r₀
    ∃ k, (runFrom I .currentPay caps π st ω k).stage = N ∧
      (runFrom I .currentPay caps π st ω k).wrong = ∅ ∧
      nativeObsCount (runFrom I .currentPay caps π st ω k) = nativeObsCount st := by
  let π := refAction I sel none i₀ R₀ r₀
  dsimp only
  by_cases hn : i < N
  · let j : Fin N := ⟨i,hn⟩
    obtain ⟨hg,hb⟩ := infinite_children I j R hrank
    let x := (ω j).1
    let u := reviewedState st j []
    have Etest : controllerTest I j R r [] = some false :=
      if_pos (show rank I j.val R = ⊤ from hrank)
    have H₀ : ((st.calls + ([] : List (I.α j)).length + I.normalCalls j : ℕ) : ℕ∞) ≤ caps.H :=
      blind_normal_fits I j R caps st.calls hH
    have Hstep := reviewed_write_step_capped I sel i₀ R₀ r₀ st j R r h [] ω false caps H₀ Etest
    have hu : u = st := reviewedState_empty st j h.reviews
    change step I .currentPay caps ω u (π u.history) =
      (if false = x then (writtenReport j u false x).advance else wrongWritten j u false x) at Hstep
    by_cases hbit : false = x
    · let t := (writtenReport j u false x).advance
      have ht : runFrom I .currentPay caps π st ω 1 = t := by
        rw [← hu] at ⊢
        exact Hstep.trans (if_pos hbit)
      have hentry : RefGoodEntry t (initMemory i₀ R₀ r₀) (i+1) R (goodChildRisk I j R r) := by
        change RefGoodEntry (writtenReport j u false x).advance _ _ _ _
        rw [← hbit]
        exact reviewed_correct_entry I st _ j R r h [] false
      have hc : ((t.calls + remainingWithCorrections I (i+1) R : ℕ) : ℕ∞) ≤ caps.H :=
        blind_good_budget I j R caps st.calls hH
      have hObs : nativeObsCount t = nativeObsCount st := by
        simp [nativeObsCount,t,writtenReport,State.advance,u,reviewedState,List.countP_append,Event.isObs]
      obtain ⟨k,hstage,hwrong,hcnt⟩ := blind_reaches_without_observing I sel hsel caps
        i₀ R₀ r₀ (i+1) (by omega) t R (goodChildRisk I j R r) hentry hg hc ω
      refine ⟨1+k,?_⟩
      rw [native_run_add,ht]
      exact ⟨hstage,hwrong,hcnt.trans hObs⟩
    · have hbn : db I j R ≠ 0 := by rw [hb]; simp
      obtain ⟨z,hz,hcompat,hzrank⟩ := hsel j R (db_nonzero_has_tool I j R hbn)
      have hzR := (Finset.mem_inter.mp hcompat).2
      let v := wrongWritten j u false x
      let t := commitPaid j v z
      have hv : runFrom I .currentPay caps π st ω 1 = v := by
        rw [← hu] at ⊢
        exact Hstep.trans (if_neg hbit)
      have HC : ((st.calls + ([] : List (I.α j)).length + I.normalCalls j + 1 : ℕ) : ℕ∞) ≤ caps.H :=
        blind_correction_fits I j R z hzR caps st.calls hH
      have hstep := ref_wrong_commit_step_capped I sel i₀ R₀ r₀ st j R r h [] ω false x hbit caps HC z hbn hz hcompat
      have ht : runFrom I .currentPay caps π st ω 2 = t := by
        rw [runFrom,hv]
        exact hstep
      have hentry : RefGoodEntry t (initMemory i₀ R₀ r₀) (i+1) (R.erase z) (badChildRisk I j R r) :=
        reviewed_commit_entry I st _ j R r h [] false x hbit z
      have hc : ((t.calls+remainingWithCorrections I (i+1) (R.erase z) : ℕ) : ℕ∞) ≤ caps.H :=
        blind_bad_budget I j R z hzR caps st.calls hH
      have hObs : nativeObsCount t = nativeObsCount st := by
        simp [nativeObsCount,t,v,commitPaid,wrongWritten,writtenReport,State.advance,u,reviewedState,
          List.countP_append,Event.isObs]
      obtain ⟨k,hstage,hwrong,hcnt⟩ := blind_reaches_without_observing I sel hsel caps
        i₀ R₀ r₀ (i+1) (by omega) t (R.erase z) (badChildRisk I j R r) hentry (hzrank.trans hb) hc ω
      refine ⟨2+k,?_⟩
      rw [native_run_add,ht]
      exact ⟨hstage,hwrong,hcnt.trans hObs⟩
  · exact ⟨0,h.stage.trans (le_antisymm hi (le_of_not_gt hn)),h.wrong,rfl⟩
termination_by N-i
decreasing_by all_goals omega

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

noncomputable def feeCharge {I : Instance N q} : Event I → ℝ
  | .executed i j => I.f i j
  | _ => 0

def paidTag {I : Instance N q} : Event I → ℕ
  | .executed _ _ => 1
  | _ => 0

noncomputable def feeSum {I : Instance N q} (st : State I) : ℝ :=
  (st.history.map feeCharge).sum

def paidCount {I : Instance N q} (st : State I) : ℕ :=
  (st.history.map paidTag).sum

theorem fee_le_fmax (I : Instance N q) (i : Fin N) (j : Fin q) (h : j ∈ I.S i) :
    I.f i j ≤ fmax I := by
  let fees := Finset.univ.biUnion fun i => (I.S i).image (I.f i)
  have H : I.f i j ∈ fees := Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ h⟩
  unfold fmax
  rw [dif_pos (show fees.Nonempty from ⟨_,H⟩)]
  exact Finset.le_max' _ _ H

theorem fmax_nonneg (I : Instance N q) : 0 ≤ fmax I := by
  by_cases h : ∃ i j, j ∈ I.S i
  · obtain ⟨i,j,hj⟩ := h
    exact (I.f_nonneg i j).trans (fee_le_fmax I i j hj)
  · unfold fmax
    dsimp only
    split
    next H =>
      obtain ⟨x,hx⟩ := H
      obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j,hj,_⟩ := Finset.mem_image.mp hx
      exact (h ⟨i,j,hj⟩).elim
    next H => exact le_rfl

theorem refAction_ne_execute (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (cap : Option (Fin N → ℕ))
    (i : ℕ) (R : Finset (Fin q)) (r : ℝ) (h : History I) (j : Fin N) :
    refAction I sel cap i R r h ≠ .execute j := by
  unfold refAction
  dsimp only
  repeat' first | split | solve | (intro h; contradiction)

theorem native_step_progress_stage_le_N (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (h : st.stage ≤ N) :
    (step I κ caps ω st a).stage ≤ N := by
  unfold step
  split
  · exact h
  · cases a <;> dsimp only <;> (try simp only [State.atStage]) <;> (repeat' first | split | solve
      | exact h
      | (simp only [State.advance,State.halt] <;> omega))

theorem fee_step_change (I : Instance N q) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (ha : ∀ j, a ≠ .execute j) :
    let t := step I .currentPay caps ω st a
    (paidCount t = paidCount st ∧ feeSum t = feeSum st ∧ t.unused = st.unused) ∨
    (paidCount t = paidCount st+1 ∧ feeSum t ≤ feeSum st+fmax I ∧
      t.stage = st.stage+1 ∧ t.unused.card+1 = st.unused.card) := by
  dsimp only
  unfold step
  split
  · left; simp
  · cases a <;> dsimp only
    case review =>
      unfold State.atStage
      split <;> (try dsimp only) <;> (repeat' first | split | solve
        | left; simp [State.halt,paidCount,feeSum,paidTag,feeCharge,List.map_append,List.sum_append])
    case write b =>
      unfold State.atStage
      split <;> (try dsimp only) <;> (repeat' first | split | solve
        | left; simp [State.advance,State.halt,paidCount,feeSum,paidTag,feeCharge,List.map_append,List.sum_append])
    case decline =>
      unfold State.atStage
      split <;> (try dsimp only) <;> (repeat' first | split | solve
        | left; simp [State.advance,State.halt,paidCount,feeSum,paidTag,feeCharge,List.map_append,List.sum_append])
    case execute j => exact (ha j rfl).elim
    case stop =>
      left
      exact ⟨rfl,rfl,rfl⟩
    case commit j =>
      unfold State.atStage
      split
      next hs =>
        split
        next hc =>
          dsimp only
          split
          next hcap =>
            right
            refine ⟨?_,?_,rfl,?_⟩
            · simp [State.advance,paidCount,paidTag,List.map_append,List.sum_append,Nat.add_assoc]
            · simp only [State.advance,feeSum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
                List.sum_cons,List.sum_nil,feeCharge,add_zero,zero_add]
              exact add_le_add (le_refl _) (fee_le_fmax I ⟨st.stage,hs⟩ j hcap.2.1)
            · have hn := Finset.card_erase_add_one hcap.2.2
              exact hn
          next _ => exact Or.inl ⟨rfl,rfl,rfl⟩
        next _ => simp only [ite_self]; exact Or.inl ⟨rfl,rfl,rfl⟩
      next _ => exact Or.inl ⟨rfl,rfl,rfl⟩

structure FeeAccounting {I : Instance N q} (st : State I) : Prop where
  stage : st.stage ≤ N
  countStage : paidCount st ≤ st.stage
  countStock : paidCount st + st.unused.card ≤ q
  budget : feeSum st ≤ (paidCount st : ℝ) * fmax I

theorem feeAccounting_step (I : Instance N q) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (ha : ∀ j, a ≠ .execute j)
    (hs : FeeAccounting st) : FeeAccounting (step I .currentPay caps ω st a) := by
  let t := step I .currentPay caps ω st a
  change FeeAccounting t
  have H := fee_step_change I caps ω st a ha
  have hm := native_step_stage_mono I .currentPay caps ω st a
  have htN : t.stage ≤ N := native_step_progress_stage_le_N I .currentPay caps ω st a hs.stage
  rcases H with ⟨hc,hf,hu⟩ | ⟨hc,hf,ht,hu⟩
  · have hc : paidCount t = paidCount st := hc
    have hu : t.unused = st.unused := hu
    have hf : feeSum t = feeSum st := hf
    exact ⟨htN,by rw [hc]; exact hs.countStage.trans hm,
      by rw [hc,hu]; exact hs.countStock,by rw [hc,hf]; exact hs.budget⟩
  · have hc : paidCount t = paidCount st+1 := hc
    have ht : t.stage = st.stage+1 := ht
    have hu : t.unused.card+1 = st.unused.card := hu
    have hf : feeSum t ≤ feeSum st+fmax I := hf
    refine ⟨htN,by rw [hc,ht]; exact Nat.succ_le_succ hs.countStage,?_,?_⟩
    · have H := hs.countStock
      rw [hc]
      omega
    · rw [hc,Nat.cast_succ,add_mul,one_mul]
      exact hf.trans (add_le_add hs.budget (le_refl _))

theorem feeAccounting_run (I : Instance N q) (caps : Caps N)
    (π : History I → Action N q) (hπ : ∀ h j, π h ≠ .execute j) (st : State I)
    (ω : Sample I) (hs : FeeAccounting st) (n : ℕ) :
    FeeAccounting (runFrom I .currentPay caps π st ω n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact feeAccounting_step I caps ω _ _ (hπ _) ih

theorem feeAccounting_entry (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (hi : i ≤ N) :
    FeeAccounting (entryState I i R) := by
  refine ⟨hi,by simp [paidCount,entryState],?_,by simp [feeSum,paidCount,entryState]⟩
  simpa [paidCount,entryState] using Finset.card_le_univ R

theorem sum_charge_split {I : Instance N q} (h : History I) :
    (h.map Event.charge).sum = (h.map Event.obsCharge).sum + (h.map feeCharge).sum := by
  induction h with
  | nil => simp
  | cons e h ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases e <;> simp [Event.charge,Event.obsCharge,feeCharge] <;> ring

theorem ref_fee_bound_pathwise (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i : ℕ) (R : Finset (Fin q)) (hi : i ≤ N) (r : ℝ) (ω : Sample I) (caps : Caps N) :
    billFrom I .currentPay caps (refAction I sel none i R r) (entryState I i R) ω ≤
      obsBillFrom I .currentPay caps (refAction I sel none i R r) (entryState I i R) ω +
        ENNReal.ofReal ((min N q : ℕ) * fmax I) := by
  let π := refAction I sel none i R r
  let st := entryState I i R
  let X (n : ℕ) := runFrom I .currentPay caps π st ω n
  let B : ℝ := ((min N q : ℕ) : ℝ) * fmax I
  change billFrom I .currentPay caps π st ω ≤ obsBillFrom I .currentPay caps π st ω + _
  unfold billFrom
  apply iSup_le
  intro n
  have H := feeAccounting_run I caps π (refAction_ne_execute I sel none i R r) st ω
    (feeAccounting_entry I i R hi) n
  have hc : paidCount (X n) ≤ min N q :=
    le_min (H.countStage.trans H.stage) (by
      have Hs : paidCount (X n) + (X n).unused.card ≤ q := H.countStock
      omega)
  have hc' : (paidCount (X n) : ℝ) ≤ ((min N q : ℕ) : ℝ) := by exact_mod_cast hc
  have hf : feeSum (X n) ≤ B :=
    H.budget.trans (mul_le_mul_of_nonneg_right hc' (fmax_nonneg I))
  have ho : 0 ≤ pastObs (X n) := by
    have H := pastObs_le_run I .currentPay caps π st ω n
    exact H
  have hb : 0 ≤ B := mul_nonneg (by positivity) (fmax_nonneg I)
  have hobs : ENNReal.ofReal (pastObs (X n)) ≤ obsBillFrom I .currentPay caps π st ω := by
    have H := le_iSup (fun k => ENNReal.ofReal (pastObs (X k) - pastObs st)) n
    change ENNReal.ofReal (pastObs (X n) - 0) ≤ _ at H
    simpa [obsBillFrom,pastObs,st,entryState,X] using H
  change ENNReal.ofReal (((X n).history.map Event.charge).sum - 0) ≤ _
  rw [sub_zero,sum_charge_split]
  change ENNReal.ofReal (pastObs (X n) + feeSum (X n)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (pastObs (X n) + B) := ENNReal.ofReal_le_ofReal (add_le_add (le_refl _) hf)
    _ = ENNReal.ofReal (pastObs (X n)) + ENNReal.ofReal B := ENNReal.ofReal_add ho hb
    _ ≤ _ := add_le_add hobs (le_refl _)

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem native_obsCount_mono (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    nativeObsCount st ≤ nativeObsCount (runFrom I κ caps π st ω k) := by
  obtain ⟨es,he⟩ := run_history_append I κ caps ω st π k
  rw [nativeObsCount,nativeObsCount,he,List.countP_append]
  omega

theorem terminal_step_obsCount (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (hstage : st.stage = N) :
    nativeObsCount (step I κ caps ω st a) = nativeObsCount st := by
  have E (f : Fin N → State I) : st.atStage f = st.halt :=
    dif_neg (by simp [hstage])
  unfold step
  split
  · rfl
  · cases a <;> dsimp only <;> (try rw [E]) <;> try rfl
    split
    · split <;> simp [nativeObsCount,List.countP_append,Event.isObs,State.halt]
    · rfl

theorem terminal_run_obsCount (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ)
    (hstage : st.stage = N) (hgood : st.wrong = ∅) :
    nativeObsCount (runFrom I κ caps π st ω k) = nativeObsCount st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H := (native_run_terminal I κ caps π st ω k hstage hgood).1
    rw [runFrom,terminal_step_obsCount I κ caps ω _ _ H,ih]

theorem blind_all_prefix_counts (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ)
    (hstage : (runFrom I κ caps π st ω k).stage = N)
    (hgood : (runFrom I κ caps π st ω k).wrong = ∅)
    (hcount : nativeObsCount (runFrom I κ caps π st ω k) = nativeObsCount st)
    (n : ℕ) :
    nativeObsCount (runFrom I κ caps π st ω n) = nativeObsCount st := by
  by_cases hn : n ≤ k
  · have H := native_obsCount_mono I κ caps π (runFrom I κ caps π st ω n) ω (k-n)
    rw [← native_run_add,Nat.add_sub_of_le hn,hcount] at H
    exact H.antisymm (native_obsCount_mono I κ caps π st ω n)
  · have E : n = k + (n-k) := by omega
    rw [E,native_run_add,terminal_run_obsCount I κ caps π _ ω _ hstage hgood,hcount]

theorem pastObs_zero_of_no_obs {I : Instance N q} (st : State I) (h : nativeObsCount st = 0) :
    pastObs st = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hist⟩ := st
  simp only [nativeObsCount,pastObs] at h ⊢
  induction hist with
  | nil => simp
  | cons e hist ih =>
    cases e <;> simp only [List.countP_cons,Event.isObs,Event.obsCharge, Bool.false_eq_true,
      if_true,if_false,List.map_cons,List.sum_cons,zero_add] at h ⊢ <;> first | exact ih h | omega

theorem exact_infinite_rank (I : Instance N q) (hrank : rank I 0 Finset.univ = ⊤) (caps : Caps N)
    (hH : ((∑ i, I.normalCalls i + min N q : ℕ) : ℕ∞) ≤ caps.H) :
    ∃ π : History I → Action N q, ∀ ω,
      (∀ n, (runFrom I .currentPay caps π (initState I) ω n).history.countP Event.isObs = 0) ∧
      SuccessFrom I .currentPay caps π (initState I) ω ∧
      billFrom I .currentPay caps π (initState I) ω ≤ ENNReal.ofReal ((min N q : ℕ) * fmax I) := by
  let sel := maximizingTool I
  let π := refAction I sel none 0 Finset.univ (1/4)
  let st := initState I
  refine ⟨π,fun ω => ?_⟩
  have Hcap : ((st.calls + remainingWithCorrections I 0 Finset.univ : ℕ) : ℕ∞) ≤ caps.H := by
    simpa [st,initState,remainingWithCorrections,futureNormalCalls] using hH
  obtain ⟨k,hs,hw,hc⟩ := blind_reaches_without_observing I sel (maximizingTool_spec I) caps
    0 Finset.univ (1/4) 0 (Nat.zero_le _) st Finset.univ (1/4)
    (reference_entry_is_good I 0 Finset.univ (1/4)) hrank Hcap ω
  have hcounts (n : ℕ) : nativeObsCount (runFrom I .currentPay caps π st ω n) = 0 :=
    (blind_all_prefix_counts I .currentPay caps π st ω k hs hw hc n).trans rfl
  refine ⟨hcounts,⟨k,hs,hw⟩,?_⟩
  have B := ref_fee_bound_pathwise I sel 0 Finset.univ (Nat.zero_le _) (1/4) ω caps
  have obs0 : obsBillFrom I .currentPay caps π st ω = 0 := by
    unfold obsBillFrom
    have H (n : ℕ) := pastObs_zero_of_no_obs _ (hcounts n)
    change (⨆ n, ENNReal.ofReal (pastObs (runFrom I .currentPay caps π st ω n) - pastObs st)) = 0
    rw [show pastObs st = 0 from rfl]
    simp only [H,sub_zero,ENNReal.ofReal_zero,iSup_const]
  change billFrom I .currentPay caps π st ω ≤ obsBillFrom I .currentPay caps π st ω + _ at B
  rwa [obs0,zero_add] at B

end ReferenceCostPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

noncomputable def refEnvelope (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (K : Fin N → ℝ)
    (i : ℕ) (R : Finset (Fin q)) (r : ℝ) : ℝ :=
  if hi : i < N then
    let j : Fin N := ⟨i,hi⟩
    if rank I i R = ⊤ then 0 else
      A I j * (Real.log (1/target I j R r) + K j) +
      refEnvelope I sel K (i+1) R (r/2) +
      target I j R r *
        (if db I j R = 0 then 0 else
          match sel j R with
          | none => 0
          | some z => refEnvelope I sel K (i+1) (R.erase z) (badChildRisk I j R r))
  else 0
termination_by N-i
decreasing_by all_goals omega

theorem refEnvelope_nonneg (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (K : Fin N → ℝ) (hK : ∀ i, 0 ≤ K i)
    (i : ℕ) (R : Finset (Fin q)) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) :
    0 ≤ refEnvelope I sel K i R r := by
  rw [refEnvelope.eq_def]
  split
  next hi =>
    let j : Fin N := ⟨i,hi⟩
    obtain ⟨hp,hp'⟩ := target_pos_le_quarter I j R r hr hr'
    by_cases hI : rank I i R = ⊤
    · simp [hI]
    · rw [if_neg hI]
      have hp1 : target I j R r ≤ 1 := hp'.trans (by norm_num)
      have hLog := Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa using hp1))
      have hSelf : 0 ≤ A I j * (Real.log (1/target I j R r) + K j) :=
        mul_nonneg (causal_A_pos I j).le (add_nonneg hLog (hK j))
      have hg := refEnvelope_nonneg I sel K hK (i+1) R (r/2) (by positivity) (by linarith)
      apply add_nonneg (add_nonneg hSelf hg)
      apply mul_nonneg hp.le
      by_cases hD : db I j R = 0
      · rw [if_pos hD]
      · rw [if_neg hD]
        cases hsel : sel j R with
        | none => exact le_rfl
        | some z =>
          have ⟨ha,hb⟩ := reference_bad_risk_range r (target I j R r) hr hp
          exact refEnvelope_nonneg I sel K hK (i+1) (R.erase z) (badChildRisk I j R r)
            (by rw [badChildRisk, if_neg hI]; exact ha) (by rw [badChildRisk, if_neg hI]; exact hb)
  next hi => exact le_rfl
termination_by N-i
decreasing_by all_goals omega

theorem reference_infinite_obs_zero (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (i : ℕ) (hi : i ≤ N)
    (st : State I) (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i R r)
    (hrank : rank I i R = ⊤) (ω : Sample I) :
    obsBillFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω = 0 := by
  let π := refAction I sel none i₀ R₀ r₀
  obtain ⟨k,hs,hw,hc⟩ := blind_reaches_without_observing I sel hsel (noCaps N) i₀ R₀ r₀ i hi st R r h hrank le_top ω
  have E (n) := blind_all_prefix_counts I .currentPay (noCaps N) π st ω k hs hw hc n
  -- Same observation count for a history extension means no new observation event.
  have H (n : ℕ) : pastObs (runFrom I .currentPay (noCaps N) π st ω n) = pastObs st := by
    obtain ⟨es,he⟩ := run_history_append I .currentPay (noCaps N) ω st π n
    have H := E n
    unfold nativeObsCount at H
    rw [he,List.countP_append] at H
    have hh : es.countP Event.isObs = 0 := by omega
    let t : State I := { st with history := es }
    have hzero := pastObs_zero_of_no_obs t hh
    unfold pastObs at hzero ⊢
    rw [he,List.map_append,List.sum_append]
    change (st.history.map Event.obsCharge).sum + (es.map Event.obsCharge).sum = _
    rw [show (es.map Event.obsCharge).sum = 0 from hzero,add_zero]
  change (⨆ n, ENNReal.ofReal (pastObs (runFrom I .currentPay (noCaps N) π st ω n) - pastObs st)) = 0
  simp only [H, sub_self,ENNReal.ofReal_zero,iSup_const]

theorem reference_obs_le_envelope (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (K : Fin N → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hLocal : ∀ i p, 0 < p → p ≤ 1 →
      (∫⁻ a, ENNReal.ofReal (I.c i) * (stopTime (sprtRule I i p) a.2 : ℝ≥0∞) ∂(stageLaw I i)) ≤
        ENNReal.ofReal (A I i * (Real.log (1/p) + K i)))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (i : ℕ) (hi : i ≤ N)
    (st : State I) (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i R r)
    (hr : 0 < r) (hr' : r ≤ 1/4) :
    (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω ∂(tapeLaw I)) ≤
      ENNReal.ofReal (refEnvelope I sel K i R r) := by
  let π := refAction I sel none i₀ R₀ r₀
  by_cases hInf : rank I i R = ⊤
  · have H (ω : Sample I) := reference_infinite_obs_zero I sel hsel i₀ R₀ r₀ i hi st R r h hInf ω
    simp only [H,lintegral_zero,zero_le]
  · have hl : i < N := by
      by_contra hn
      exact hInf ((reference_rank_verified I).2.1 i R (le_of_not_gt hn))
    let j : Fin N := ⟨i,hl⟩
    let p := target I j R r
    let g := refEnvelope I sel K (i+1) R (r/2)
    let b := if db I j R = 0 then 0 else
      match sel j R with
      | none => 0
      | some z => refEnvelope I sel K (i+1) (R.erase z) (badChildRisk I j R r)
    have hg : 0 ≤ g := refEnvelope_nonneg I sel K hK (i+1) R (r/2) (by positivity) (by linarith)
    obtain ⟨hp,hp'⟩ := target_pos_le_quarter I j R r hr hr'
    have hB := reference_bad_risk_range r p hr hp
    have hBp : 0 < badChildRisk I j R r := by rw [badChildRisk,if_neg hInf]; exact hB.1
    have hBq : badChildRisk I j R r ≤ 1/4 := by rw [badChildRisk,if_neg hInf]; exact hB.2
    have hb : 0 ≤ b := by
      unfold b
      split
      · exact le_rfl
      · cases sel j R with
        | none => exact le_rfl
        | some z => exact refEnvelope_nonneg I sel K hK (i+1) (R.erase z) _ hBp hBq
    have hh := ref_observation_stage_recurrence I sel hsel i₀ R₀ r₀ st j R r h hr hr' hInf
      (ENNReal.ofReal g) (ENNReal.ofReal b) (by
        dsimp only
        intro t ht
        have E : goodChildRisk I j R r = r/2 := if_neg hInf
        rw [E] at ht
        exact reference_obs_le_envelope I sel hsel K hK hLocal i₀ R₀ r₀ (i+1) (by omega)
          t R (r/2) ht (by positivity) (by linarith)) (by
        dsimp only
        intro z hz hdb hs t ht
        have E : b = refEnvelope I sel K (i+1) (R.erase z) (badChildRisk I j R r) := by
          simp [b,hdb,hs]
        rw [E]
        exact reference_obs_le_envelope I sel hsel K hK hLocal i₀ R₀ r₀ (i+1) (by omega)
          t (R.erase z) (badChildRisk I j R r) ht hBp hBq)
    have H : (∫⁻ a, refTestBill I j R r a ∂(stageLaw I j)) ≤
        ENNReal.ofReal (A I j * (Real.log (1/p) + K j)) := by
      have E : controllerTest I j R r = sprtRule I j p := by
        funext ys
        exact if_neg hInf
      simp only [refTestBill,E]
      exact hLocal j p hp (hp'.trans (by norm_num))
    have EN : refEnvelope I sel K i R r = A I j * (Real.log (1/p)+K j) + g + p*b := by
      rw [refEnvelope.eq_def,dif_pos hl,if_neg hInf]
    have hn : 0 ≤ A I j * (Real.log (1/p) + K j) :=
      mul_nonneg (causal_A_pos I j).le
        (add_nonneg (Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa using hp'.trans (by norm_num : (1/4 : ℝ) ≤ 1)))) (hK j))
    refine hh.trans ((add_le_add (add_le_add H (le_refl _)) (le_refl _)).trans_eq ?_)
    rw [EN, mul_comm (ENNReal.ofReal b),← ENNReal.ofReal_mul hp.le,
      ← ENNReal.ofReal_add hn hg,← ENNReal.ofReal_add (add_nonneg hn hg) (mul_nonneg hp.le hb)]
termination_by N-i
decreasing_by all_goals omega

end ReferenceCostPK
end CausalFailureRank

end

section
open Filter Topology Asymptotics
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK

theorem iterLog_next (d : ℕ) (t : ℝ) : iterLog (d+1) t = Real.log (iterLog d t) := by
  simp [iterLog,Function.iterate_succ_apply']

theorem iterLog_atTop (d : ℕ) : Tendsto (iterLog d) atTop atTop := by
  induction d with
  | zero => exact tendsto_id
  | succ d ih =>
    change Tendsto (fun t => iterLog (d+1) t) atTop atTop
    simp_rw [iterLog_next]
    exact Real.tendsto_log_atTop.comp ih

theorem iterLog_eventually_pos (d : ℕ) : ∀ᶠ t : ℝ in atTop, 0 < iterLog d t :=
  (iterLog_atTop d).eventually_gt_atTop 0

theorem iterLog_step_ratio (d : ℕ) :
    Tendsto (fun t => iterLog (d+1) t/iterLog d t) atTop (𝓝 0) := by
  have H := (isLittleO_iff_tendsto' (f := Real.log) (g := fun t : ℝ => t)
    (Filter.Eventually.of_forall fun x hx => by simp [hx])).mp Real.isLittleO_log_id_atTop
  simpa only [Function.comp_def,iterLog_next] using H.comp (iterLog_atTop d)

theorem iterLog_ratio_zero {k d : ℕ} (H : k < d) :
    Tendsto (fun t => iterLog d t/iterLog k t) atTop (𝓝 0) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : k=d
    · subst k
      exact iterLog_step_ratio d
    · have hlt : k < d := by omega
      have W := (iterLog_step_ratio d).mul (ih hlt)
      rw [zero_mul] at W
      apply W.congr'
      filter_upwards [iterLog_eventually_pos d] with t hp
      field_simp [hp.ne']

def Scaled (f : ℝ → ℝ) (d : ℕ) (a : ℝ) : Prop :=
  Tendsto (fun t => f t/iterLog d t) atTop (𝓝 a)

theorem scaled_scale_zero {f : ℝ → ℝ} {a : ℝ} {k d : ℕ} (H : Scaled f d a) (h : k < d) :
    Scaled f k 0 := by
  have E := H.mul (iterLog_ratio_zero h)
  rw [mul_zero] at E
  apply E.congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  field_simp [hp.ne']

theorem scaled_add {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => f t+g t) d (a+b) := by
  simpa only [Scaled,add_div] using H.add K

theorem scaled_sub {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => f t-g t) d (a-b) := by
  simpa only [Scaled,sub_div] using H.sub K

theorem scaled_congr {f g : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (E : f =ᶠ[atTop] g) :
    Scaled g d a := by
  apply H.congr'
  filter_upwards [E] with t h
  simp [h]

theorem scaled_eventual_compare {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ}
    (H : Scaled f d a) (K : Scaled g d b) (h : a < b) :
    ∀ᶠ t : ℝ in atTop, f t < g t := by
  filter_upwards [H.eventually_lt K h,iterLog_eventually_pos d] with t he hp
  exact (div_lt_div_iff_of_pos_right hp).mp he

theorem scaled_min {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => min (f t) (g t)) d (min a b) := by
  apply (H.min K).congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact ((strictMono_div_right_of_pos hp).monotone.map_min).symm

theorem scaled_zero_const (d : ℕ) : Scaled (fun _ => 0) d 0 := by
  unfold Scaled
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))

theorem scaled_self (d : ℕ) : Scaled (iterLog d) d 1 := by
  apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact (div_self hp.ne').symm

theorem scaled_identity : Scaled (fun t => t) 0 1 := scaled_self 0

theorem scaled_tends_atTop {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (ha : 0 < a) :
    Tendsto f atTop atTop := by
  have E : Tendsto (fun t => (f t/iterLog d t)*iterLog d t) atTop atTop :=
    H.pos_mul_atTop ha (iterLog_atTop d)
  apply E.congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact div_mul_cancel₀ _ hp.ne'

theorem scaled_log {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (ha : 0 < a) :
    Scaled (fun t => Real.log (f t)) (d+1) 1 := by
  have P := (scaled_tends_atTop H ha).eventually_gt_atTop 0
  have M : Tendsto (fun t => Real.log (f t/iterLog d t)) atTop (𝓝 (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp H
  have Z := M.div_atTop (iterLog_atTop (d+1))
  have C := (scaled_self (d+1)).add Z
  rw [add_zero] at C
  apply C.congr'
  filter_upwards [P,iterLog_eventually_pos d,iterLog_eventually_pos (d+1)] with t hf hd hs
  rw [Real.log_div hf.ne' hd.ne']
  change iterLog (d+1) t/iterLog (d+1) t +
      (Real.log (f t)-Real.log (iterLog d t))/iterLog (d+1) t =
      Real.log (f t)/iterLog (d+1) t
  rw [← add_div,iterLog_next]
  ring

end ReferenceCostPK
end CausalFailureRank
end

section
open Filter Topology
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK

theorem scaled_constant_zero (d : ℕ) (c : ℝ) :
    Scaled (fun _ => c) d 0 := tendsto_const_nhds.div_atTop (iterLog_atTop d)

theorem scaled_div_const {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (c : ℝ) :
    Scaled (fun t => f t/c) d (a/c) := by
  unfold Scaled
  simpa only [div_div,mul_comm c] using H.div_const c

theorem scaled_ceil {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a)
    (h : ∀ᶠ t : ℝ in atTop, 0 ≤ f t) :
    Scaled (fun t => (⌈f t⌉₊ : ℝ)) d a := by
  have B := scaled_add H (scaled_constant_zero d 1)
  rw [add_zero] at B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H B
  · filter_upwards [iterLog_eventually_pos d] with t ht
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) ht.le
  · filter_upwards [h,iterLog_eventually_pos d] with t hn ht
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hn).le ht.le

theorem B_scaled (j : ℕ) (h : 1 ≤ j) :
    Scaled (fun t => (B j (1/t):ℝ)) j (1/Real.log 2) := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  induction k with
  | zero =>
    have H := scaled_div_const (scaled_self 1) (Real.log 2)
    have J := scaled_ceil H ((iterLog_eventually_pos 1).mono fun _ ht =>
      (div_pos ht (Real.log_pos (by norm_num))).le)
    apply scaled_congr J
    exact Eventually.of_forall fun t => by simp [B,iterLog,Real.logb]
  | succ k ih =>
    have K := scaled_add (scaled_constant_zero (k+1) 2) (ih (by omega))
    rw [zero_add] at K
    have H := scaled_log K (one_div_pos.mpr (Real.log_pos (by norm_num)))
    have V := scaled_div_const H (Real.log 2)
    have J := scaled_ceil V (Eventually.of_forall fun t =>
      div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (B (k+1) (1/t))])) (Real.log_pos (by norm_num)).le)
    apply scaled_congr J
    exact Eventually.of_forall fun t => by rfl

theorem pj_targets_atTop (j : ℕ) (h : 1 ≤ j) :
    (∃ K : ℝ, ∀ᶠ t : ℝ in atTop, |Real.log (1/pj j (1/t)) - iterLog (j+1) t| ≤ K) ∧
    ∃ K : ℝ, ∀ᶠ t : ℝ in atTop, |pj j (1/t)*iterLog j t| ≤ K := by
  let c := 4 * (1/Real.log 2)
  have hc : 0 < c := mul_pos (by norm_num) (one_div_pos.mpr (Real.log_pos (by norm_num)))
  have F := scaled_add (scaled_constant_zero j 1) (B_scaled j h)
  rw [zero_add] at F
  have H := F.const_mul 4
  have Y : Tendsto (fun t => (4*(1+(B j (1/t):ℝ)))/iterLog j t) atTop (𝓝 c) := by
    simpa only [mul_div_assoc] using H
  have P := (Real.continuousAt_log hc.ne').tendsto.comp Y
  have Q : Tendsto (fun t => pj j (1/t) * iterLog j t) atTop (𝓝 c⁻¹) := by
    apply (Y.inv₀ hc.ne').congr'
    exact Eventually.of_forall fun t => by simp [pj,div_eq_mul_inv,mul_comm]
  constructor
  · refine ⟨|Real.log c|+1,?_⟩
    have L := (tendsto_order.mp P.abs).2 _ (by linarith : |Real.log c| < |Real.log c|+1)
    filter_upwards [L,iterLog_eventually_pos j] with t ht hp
    have D : 0 < 4*(1+(B j (1/t):ℝ)) := by positivity
    change |Real.log (4*(1+(B j (1/t):ℝ))/iterLog j t)| < _ at ht
    rw [Real.log_div D.ne' hp.ne'] at ht
    rw [iterLog_next,show 1 / pj j (1/t) = 4*(1+(B j (1/t):ℝ)) by simp [pj]]
    exact ht.le
  · refine ⟨|c⁻¹|+1,?_⟩
    exact ((tendsto_order.mp Q.abs).2 _ (by linarith : |c⁻¹| < |c⁻¹|+1)).mono fun _ ht => ht.le

end ReferenceCostPK
end CausalFailureRank
end

section
open scoped ENNReal Classical BigOperators
set_option autoImplicit false
namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem rank_stage_le_next (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) :
    rank I i R ≤ rank I (i+1) R := by
  by_cases h : i < N
  · have H := gameRank_rec I.S ⟨i,h⟩ R
    change rank I i R = min (rank I (i+1) R) (1+db I ⟨i,h⟩ R) at H
    rw [H]
    exact min_le_left _ _
  · rw [show rank I (i+1) R = ⊤ from gameRank_at_end I.S (i+1) R (by omega)]
    exact le_top

theorem rank_stage_mono (I : Instance N q) (R : Finset (Fin q)) :
    Monotone fun i => rank I i R :=
  monotone_nat_of_le_succ (rank_stage_le_next I R)

theorem rank_le_bad_add (I : Instance N q) (R : Finset (Fin q)) (j : Fin N) :
    rank I j.val R ≤ db I j R+1 := by
  have H := gameRank_rec I.S j R
  change rank I j.val R = min _ _ at H
  rw [H]
  simpa [add_comm,db] using
    (min_le_right (gameRank I.S (j.val+1) R) (1+gameBadRank I.S j R))

theorem C_at_step (I : Instance N q) (R : Finset (Fin q)) (i : Fin N) (hn : rank I i.val R ≠ ⊤) :
    C I i.val R =
      (if rank I (i.val+1) R = rank I i.val R then C I (i.val+1) R else 0) +
      (if db I i R+1 = rank I i.val R then A I i else 0) := by
  rw [C.eq_def,dif_pos i.isLt,if_neg hn]

theorem finite_rank_is_stage (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) {d : ℕ}
    (hn : rank I i R = d) : i < N := by
  by_contra hl
  have H : rank I i R = ⊤ := gameRank_at_end I.S i R (Nat.le_of_not_gt hl)
  exact ENat.natCast_ne_top d (hn.symm.trans H)

theorem C_positive_of_finite (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) (d : ℕ)
    (hn : rank I i R = d) : 0 < C I i R := by
  have hi := finite_rank_is_stage I R i hn
  let j : Fin N := ⟨i,hi⟩
  have hnot : rank I i R ≠ ⊤ := hn ▸ ENat.natCast_ne_top d
  rw [C_at_step I R j hnot]
  by_cases H : rank I (i+1) R = rank I i R
  · rw [if_pos H]
    have K := C_positive_of_finite I R (i+1) d (H.trans hn)
    have h0 : 0 ≤ (if db I j R+1 = rank I i R then A I j else 0) := by
      split
      · exact (causal_A_pos I j).le
      · exact le_rfl
    linarith
  · have E : db I j R+1 = rank I i R := by
      have L := rank_stage_le_next I R i
      have H' : rank I i R < rank I (i+1) R := lt_of_le_of_ne L (Ne.symm H)
      have V : rank I i R = min (rank I (i+1) R) (db I j R+1) := by
        have RR := gameRank_rec I.S j R
        change rank I i R = min (rank I (i+1) R) (1+db I j R) at RR
        rw [add_comm (db I j R) 1]
        exact RR
      exact (min_eq_right_iff.mpr (by
        by_contra hf
        rw [min_eq_left (le_of_lt (lt_of_not_ge hf))] at V
        exact H V.symm)).symm.trans V.symm
    rw [if_neg H,if_pos E,zero_add]
    exact causal_A_pos I j
termination_by N-i
decreasing_by omega

end ReferenceCostPK
end CausalFailureRank
end

section

open Filter Topology
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK

theorem ref_scaled_mul {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (c : ℝ) :
    Scaled (fun t => c * f t) d (c*a) := by
  simpa only [Scaled,mul_div_assoc] using H.const_mul c

theorem ref_scaled_at_dilation (c : ℝ) (hc : 0 < c) (d : ℕ) :
    Scaled (fun t => iterLog d (c*t)) d (if d=0 then c else 1) := by
  induction d with
  | zero =>
    simpa [iterLog] using ref_scaled_mul scaled_identity c
  | succ d ih =>
    have hpos : 0 < (if d=0 then c else (1:ℝ)) := by split <;> positivity
    simpa only [Nat.succ_ne_zero,if_false, ← iterLog_next] using scaled_log ih hpos

theorem ref_scaled_dilate {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (hd : 0 < d)
    (c : ℝ) (hc : 0 < c) :
    Scaled (fun t => f (c*t)) d a := by
  have E : Tendsto (fun t : ℝ => c*t) atTop atTop := by
    exact tendsto_id.const_mul_atTop hc
  have A := H.comp E
  have B := ref_scaled_at_dilation c hc d
  rw [if_neg hd.ne'] at B
  have J := A.mul B
  rw [mul_one] at J
  apply J.congr'
  filter_upwards [E.eventually (iterLog_eventually_pos d)] with t ht
  change f (c*t) / iterLog d (c*t) * (iterLog d (c*t) / iterLog d t) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ ht.ne']

theorem ref_scaled_target (j : ℕ) (h : 1 ≤ j) :
    Scaled (fun t => Real.log (1/pj j (1/t))) (j+1) 1 := by
  have BB := scaled_add (scaled_constant_zero j 1) (B_scaled j h)
  rw [zero_add] at BB
  have J := scaled_log (ref_scaled_mul BB 4) (by positivity)
  apply scaled_congr J
  exact Eventually.of_forall fun t => by simp [pj]

theorem ref_bad_risk_tends_zero (j : ℕ) (h : 1 ≤ j) :
    Tendsto (fun t : ℝ => min (1/4) ((1/t)/(2*pj j (1/t)))) atTop (𝓝 0) := by
  have BB := scaled_add (scaled_constant_zero j 1) (B_scaled j h)
  rw [zero_add] at BB
  have H := scaled_scale_zero (ref_scaled_mul BB 2) (show 0 < j by omega)
  have J : Tendsto (fun t : ℝ => (1/t)/(2*pj j (1/t))) atTop (𝓝 0) := by
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change 2*(1+(B j (1/t):ℝ))/t = _
    have hB : 0 < (1+(B j (1/t):ℝ)) := by positivity
    unfold pj
    field_simp
    <;> ring
  simpa [min_eq_right (by norm_num : (0:ℝ) ≤ 1/4)] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1/4:ℝ)) atTop (𝓝 (1/4:ℝ))).min J)

theorem ref_iterlog_mono_tail (d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ MonotoneOn (iterLog d) (Set.Ici a) := by
  induction d with
  | zero =>
    exact ⟨1,by norm_num,fun _ _ _ _ h => h⟩
  | succ d ih =>
    obtain ⟨a,ha,hM⟩ := ih
    obtain ⟨b,hb⟩ := eventually_atTop.mp (iterLog_eventually_pos d)
    refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
    intro x hx y hy hxy
    change max a b ≤ x at hx
    change max a b ≤ y at hy
    have hx' : x ∈ Set.Ici a := (le_max_left a b).trans hx
    have hy' : y ∈ Set.Ici a := (le_max_left a b).trans hy
    simp only [iterLog_next]
    exact Real.log_le_log (hb x ((le_max_right _ _).trans hx))
      (hM hx' hy' hxy)

theorem ref_scaled_weighted_zero {f k p : ℝ → ℝ} {a : ℝ} {j d : ℕ}
    (H : Scaled f j a) (hk : Tendsto k atTop atTop)
    (hkt : ∀ᶠ t in atTop, k t ≤ t) (hp : ∀ᶠ t in atTop, 0 ≤ p t)
    (hB : ∃ K : ℝ, ∀ᶠ t in atTop, |p t * iterLog j t| ≤ K) :
    Scaled (fun t => p t * f (k t)) d 0 := by
  obtain ⟨K,hK⟩ := hB
  obtain ⟨b,_,hM⟩ := ref_iterlog_mono_tail j
  have E := (tendsto_order.mp (H.comp hk).abs).2 (|a|+1) (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scaled_constant_zero d (-((|a|+1)*|K|))) (scaled_constant_zero d ((|a|+1)*|K|))
  · filter_upwards [E,hp,hK,hkt,hk.eventually_ge_atTop b,eventually_ge_atTop b,
      iterLog_eventually_pos d,hk.eventually (iterLog_eventually_pos j)] with t e hpt kB lekt kb tb dt kj
    apply div_le_div_of_nonneg_right _ dt.le
    have B : p t * iterLog j (k t) ≤ |K| := calc
      _ ≤ p t * iterLog j t := mul_le_mul_of_nonneg_left (hM kb tb lekt) hpt
      _ ≤ |p t * iterLog j t| := le_abs_self _
      _ ≤ |K| := kB.trans (le_abs_self _)
    change |f (k t) / iterLog j (k t)| < _ at e
    have hF : |f (k t)| ≤ (|a|+1)*iterLog j (k t) := by
      exact (div_le_iff₀ kj).mp (by simpa only [abs_div,abs_of_pos kj] using e.le)
    have hP := (mul_le_mul_of_nonneg_left hF hpt).trans
      (show p t * ((|a|+1)*iterLog j (k t)) ≤ (|a|+1)*|K| by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left B (by positivity))
    rw [← abs_of_nonneg hpt,← abs_mul] at hP
    exact (abs_le.mp hP).1
  · filter_upwards [E,hp,hK,hkt,hk.eventually_ge_atTop b,eventually_ge_atTop b,
      iterLog_eventually_pos d,hk.eventually (iterLog_eventually_pos j)] with t e hpt kB lekt kb tb dt kj
    apply div_le_div_of_nonneg_right _ dt.le
    have B : p t * iterLog j (k t) ≤ |K| := calc
      _ ≤ p t * iterLog j t := mul_le_mul_of_nonneg_left (hM kb tb lekt) hpt
      _ ≤ |p t * iterLog j t| := le_abs_self _
      _ ≤ |K| := kB.trans (le_abs_self _)
    change |f (k t) / iterLog j (k t)| < _ at e
    have hF : |f (k t)| ≤ (|a|+1)*iterLog j (k t) := by
      exact (div_le_iff₀ kj).mp (by simpa only [abs_div,abs_of_pos kj] using e.le)
    have hP := (mul_le_mul_of_nonneg_left hF hpt).trans
      (show p t * ((|a|+1)*iterLog j (k t)) ≤ (|a|+1)*|K| by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left B (by positivity))
    rw [← abs_of_nonneg hpt,← abs_mul] at hP
    exact (abs_le.mp hP).2

end ReferenceCostPK
end CausalFailureRank
end

section

open Filter Topology
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK
variable {N q : ℕ}

theorem refEnvelope_at_infinite (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (K : Fin N → ℝ)
    (i : ℕ) (R : Finset (Fin q)) (r : ℝ) (hi : rank I i R = ⊤) :
    refEnvelope I sel K i R r = 0 := by
  rw [refEnvelope.eq_def]
  split <;> simp [hi]

theorem ref_finite_rank_pos (I : Instance N q) (i : ℕ) (R : Finset (Fin q))
    (d : ℕ) (hr : rank I i R = d) : 0 < d := by
  by_contra hn
  have hd : d = 0 := by omega
  have H := (rank_above_iff I.S i R 0).2 (handles_zero I.S i R)
  change (0 : ℕ∞) < rank I i R at H
  simp [hr,hd] at H

noncomputable def refBadInverse (j : ℕ) (t : ℝ) : ℝ :=
  (min (1/4) ((1/t)/(2*pj j (1/t))))⁻¹

theorem refBadInverse_top (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (refBadInverse j) atTop atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ref_bad_risk_tends_zero j hj)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change 0 < min (1/4) ((1/t)/(2*pj j (1/t)))
  exact lt_min (by norm_num) (by unfold pj; positivity)

theorem refBadInverse_le (j : ℕ) : ∀ᶠ t : ℝ in atTop, refBadInverse j t ≤ t := by
  filter_upwards [eventually_ge_atTop (4:ℝ)] with t ht
  have hT : 0 < t := by linarith
  have hp : 0 < pj j (1/t) := by unfold pj; positivity
  have hP : pj j (1/t) ≤ 1/4 := by
    unfold pj
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α:=ℝ) (B j (1/t))]
  have hR : 1/t ≤ min (1/4) ((1/t)/(2*pj j (1/t))) := by
    refine le_min (one_div_le_one_div_of_le (by norm_num) ht) ?_
    apply (le_div_iff₀ (by positivity)).mpr
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  unfold refBadInverse
  simpa [one_div,hT.ne'] using one_div_le_one_div_of_le (one_div_pos.mpr hT) hR

theorem refScaledLogHalf :
    Scaled (fun t : ℝ => Real.log (1 / ((1/t)/2))) 1 1 := by
  apply scaled_congr (ref_scaled_at_dilation 2 (by norm_num) 1)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [iterLog,Function.iterate_one]
  rw [show 1 / ((1/t)/2) = 2*t from by field_simp]

theorem refEnvelope_scaled (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (K : Fin N → ℝ) (i : ℕ) (R : Finset (Fin q)) (d : ℕ) (hd : rank I i R = d) :
    Scaled (fun t => refEnvelope I sel K i R (1/t)) d (C I i R) := by
  have hi := finite_rank_is_stage I R i hd
  let j : Fin N := ⟨i,hi⟩
  have hnot : rank I i R ≠ ⊤ := hd.trans_ne (ENat.natCast_ne_top d)
  have dp := ref_finite_rank_pos I i R d hd
  let gd := if rank I (i+1) R = rank I i R then C I (i+1) R else 0
  let ld := if db I j R + 1 = rank I i R then A I j else 0
  have hdb : db I j R ≠ ⊤ := by
    intro ht
    have hg : rank I (i+1) R = ⊤ := top_unique (ht ▸ gameBadRank_le I.S j R)
    apply hnot
    have H := gameRank_rec I.S j R
    change rank I i R = min (rank I (i+1) R) (1+db I j R) at H
    simpa [hg,ht] using H
  let b := (db I j R).toNat
  have hb : (b : ℕ∞) = db I j R := ENat.coe_toNat hdb
  have hcast : ((b+1 : ℕ) : ℕ∞) = (b : ℕ∞)+1 := by simp
  have hleB : d ≤ b+1 := by
    have H := rank_le_bad_add I R j
    change rank I i R ≤ db I j R+1 at H
    rw [hd,← hb,← hcast] at H
    exact ENat.coe_le_coe.mp H
  have hg : Scaled (fun t => refEnvelope I sel K (i+1) R ((1/t)/2)) d gd := by
    by_cases hI : rank I (i+1) R = ⊤
    · have hne : rank I (i+1) R ≠ rank I i R := hI.trans_ne hnot.symm
      simpa [gd,hne,refEnvelope_at_infinite I sel K (i+1) R _ hI] using scaled_zero_const d
    · let g := (rank I (i+1) R).toNat
      have hG : rank I (i+1) R = (g : ℕ∞) := (ENat.coe_toNat hI).symm
      have hg0 := ref_finite_rank_pos I (i+1) R g hG
      have hg1 := ref_scaled_dilate (refEnvelope_scaled I sel hsel K (i+1) R g hG) hg0 2 (by norm_num)
      have hg2 : Scaled (fun t => refEnvelope I sel K (i+1) R ((1/t)/2)) g (C I (i+1) R) := by
        apply scaled_congr hg1
        filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        rw [show 1/(2*t) = (1/t)/2 from by field_simp]
      have hleG : d ≤ g := by simpa [hd,hG] using rank_stage_le_next I R i
      by_cases hEq : g=d
      · simpa [gd,hG,hd,hEq] using hg2
      · have hne : rank I (i+1) R ≠ rank I i R := by simpa [hG,hd] using hEq
        simpa [gd,hne] using scaled_scale_zero hg2 (lt_of_le_of_ne hleG (Ne.symm hEq))
  have self : Scaled (fun t => A I j * (Real.log (1/target I j R (1/t)) + K j)) d ld := by
    have H : Scaled (fun t => Real.log (1/target I j R (1/t))) (b+1) 1 := by
      by_cases hz : b=0
      · have hz' : db I j R = 0 := hb.symm.trans (by simp [hz])
        simpa [target,hz,hz'] using refScaledLogHalf
      · have hz' : db I j R ≠ 0 := by
          intro h
          simpa [h,b] using hz
        simpa [target,hz',b] using ref_scaled_target b (by omega)
    have HH := ref_scaled_mul (scaled_add H (scaled_constant_zero (b+1) (K j))) (A I j)
    simp only [add_zero,mul_one] at HH
    by_cases hEq : b+1=d
    · have he : db I j R+1 = rank I i R := by rw [← hb,hd,← hcast]; exact congrArg Nat.cast hEq
      simpa [ld,he,hEq] using HH
    · have hne : db I j R+1 ≠ rank I i R := by rw [← hb,hd,← hcast]; exact fun h => hEq (ENat.coe_inj.mp h)
      simpa [ld,hne] using scaled_scale_zero HH (lt_of_le_of_ne hleB (Ne.symm hEq))
  have bad : Scaled (fun t => target I j R (1/t) *
        (if db I j R = 0 then 0 else
          match sel j R with
          | none => 0
          | some z => refEnvelope I sel K (i+1) (R.erase z) (badChildRisk I j R (1/t)))) d 0 := by
    by_cases hz : db I j R = 0
    · simpa [hz] using scaled_zero_const d
    obtain ⟨z,hs,_,hB⟩ := hsel j R (db_nonzero_has_tool I j R hz)
    have hr : rank I (i+1) (R.erase z) = b := hB.trans hb.symm
    have hb1 : 1 ≤ b := ref_finite_rank_pos I (i+1) (R.erase z) b hr
    have ind := refEnvelope_scaled I sel hsel K (i+1) (R.erase z) b hr
    have bw := ref_scaled_weighted_zero ind (refBadInverse_top b hb1) (refBadInverse_le b)
      (p := fun t => pj b (1/t))
      (Eventually.of_forall fun _ => by unfold pj; positivity) (pj_targets_atTop b hb1).2 (d := d)
    apply scaled_congr bw
    exact Eventually.of_forall fun t => by
      simp only [hz,if_false,hs,target, badChildRisk,j,hnot,refBadInverse,one_div,inv_inv]
      rfl
  have X := scaled_add (scaled_add self hg) bad
  have C' : C I i R = gd + ld := C_at_step I R j hnot
  rw [add_zero,add_comm ld gd,← C'] at X
  apply scaled_congr X
  exact Eventually.of_forall fun t => by
    (conv_rhs => dsimp only; rw [refEnvelope.eq_def,dif_pos hi,if_neg hnot]) <;> rfl
termination_by N-i
decreasing_by all_goals omega

end ReferenceCostPK
end CausalFailureRank
end

section

open MeasureTheory Filter Topology
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace ReferenceCostPK

variable {N q : ℕ}

/-- **Reference controller cost.** Zang, Li, Jin, Xu, *Causal Failure Rank Determines Statistical Depth*, preprint (STOC 2027 submission, version of 2026-11-03, sha256 721c8b0d…), App. B.4, p.18: "Comparing the terms therefore gives exactly (2)
as an upper bound. Every actual correction, including one on a later-failing path, is charged. Their
pathwise total is at most min(N, q)f_max, which is O(1) and does not affect any finite-depth divergent
leading term."

**Formalization Note.** Three clauses: the expected observation cost at finite rank, with the threshold
`r₀` following `sel`, `i`, `R`, `ε`; no observation at infinite rank (rule 1); the pathwise correction
bill, as `bill ≤ observation part + min(N,q) f_max`. -/
theorem reference_cost (I : Instance N q) (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (hsel : IsBadChildSelection I sel) (i : ℕ) (hi : i ≤ N) (R : Finset (Fin q)) :
    (∀ d : ℕ, rank I i R = d → ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → r ≤ 1 / 4 →
      ∫⁻ ω, obsBillFrom I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R) ω
          ∂(tapeLaw I) ≤
        ENNReal.ofReal ((1 + ε) * C I i R * iterLog d (1 / r))) ∧
    (rank I i R = ⊤ → ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ∀ ω,
      obsBillFrom I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R) ω = 0) ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ∀ ω,
      billFrom I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R) ω ≤
        obsBillFrom I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R) ω +
          ENNReal.ofReal ((min N q : ℕ) * fmax I) := by
  choose K hK hLocal using fun j => reference_local_cost_bound I j
  refine ⟨?_,?_,?_⟩
  · intro d hd eps hep
    have hc := C_positive_of_finite I R i d hd
    have hlimit := refEnvelope_scaled I sel hsel K i R d hd
    have hE := (tendsto_order.mp hlimit).2 ((1+eps)*C I i R) (by nlinarith)
    obtain ⟨a,ha⟩ := eventually_atTop.mp (hE.and (iterLog_eventually_pos d))
    let l := max a 1
    have hl : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨1/l,one_div_pos.mpr hl,?_⟩
    intro r hp hr hq
    have htr : l ≤ 1/r := by
      have E := one_div_le_one_div_of_le hp hr.le
      simpa [one_div,hl.ne'] using E
    obtain ⟨hU,hD⟩ := ha (1/r) ((le_max_left _ _).trans htr)
    have hEnv : refEnvelope I sel K i R r ≤ (1+eps)*C I i R*iterLog d (1/r) := by
      have H := (div_lt_iff₀ hD).mp hU
      simpa [one_div,hp.ne'] using H.le
    exact (reference_obs_le_envelope I sel hsel K hK hLocal i R r i hi (entryState I i R) R r
      (reference_entry_is_good I i R r) hp hq).trans (ENNReal.ofReal_le_ofReal hEnv)
  · intro ht r hp hq w
    exact reference_infinite_obs_zero I sel hsel i R r i hi (entryState I i R) R r
      (reference_entry_is_good I i R r) ht w
  · intro r hp hq w
    exact ref_fee_bound_pathwise I sel i R hi r w (noCaps N)

end ReferenceCostPK
end CausalFailureRank

end

section
open MeasureTheory CausalFailureRank CausalFailureRank.ReferenceCostPK
open scoped ENNReal Classical
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (hsel : IsBadChildSelection I sel) (i : ℕ) (hi : i ≤ N) (R : Finset (Fin q)) :
    (∀ d : ℕ, rank I i R = d → ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → r ≤ 1 / 4 →
      ∫⁻ ω, obsBillFrom I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R) ω
          ∂(tapeLaw I) ≤
        ENNReal.ofReal ((1 + ε) * C I i R * iterLog d (1 / r))) ∧
    (rank I i R = ⊤ → ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ∀ ω,
      obsBillFrom I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R) ω = 0) ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ∀ ω,
      billFrom I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R) ω ≤
        obsBillFrom I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R) ω +
          ENNReal.ofReal ((min N q : ℕ) * fmax I) := by
  exact CausalFailureRank.ReferenceCostPK.reference_cost I sel hsel i hi R

end
