-- Prove2me | solution 1 for InterviewSched.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:15.981613+00:00
-- url     : https://prove2.me/submissions/23157bcc-c3c8-4da9-9042-a20ee5b38efd

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

open Classical MeasureTheory InterviewSched
open scoped ENNReal

variable {n m : ℕ} {I : Instance n m} {ω : ValueTable n m}

private theorem getStep {t : ℕ} {e : StepInfo n m} (he : alg1Info I ω t = some e) :
    step I ω (alg1Trace I ω (t - 1)) = some (e, alg1Trace I ω t) := by
  cases t with
  | zero => simp [alg1Info, iterInfo] at he
  | succ t =>
    simp only [alg1Info, iterInfo, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Option.map_eq_some_iff] at he
    obtain ⟨⟨a, s⟩, hs, h⟩ := he
    change a = e at h
    subst a
    simp [alg1Trace, stateAt, hs]

private theorem interviewSpec {s s' : State n m} {i : Fin n} {j : Fin m}
    (h : step I ω s = some (⟨i, j, Act.interview⟩, s')) :
    selectApplicant s = some i ∧ pickPosition I ω s i = some j ∧
    (i, j) ∉ s.Z ∧ posVal I ω s.Z s.μ j < (I.U j i : WithBot ℝ) ∧
    s' = { s with Z := insert (i, j) s.Z } := by
  unfold step at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · rename_i hcond
    cases h
    exact ⟨by assumption, by assumption, hcond.1, by simpa [uZ, hcond.1] using hcond.2, rfl⟩
  · split at h
    · split at h <;> cases h
    · cases h

private theorem active {s : State n m} {i : Fin n} (hi : selectApplicant s = some i) :
    IsActive s i := by
  unfold selectApplicant at hi
  simpa using List.find?_some hi

private theorem found {μ : Matching n m} {i : Fin n} {j : Fin m}
    (h : partner μ j = some i) : μ i = some j := by
  unfold partner at h
  simpa using List.find?_some h

private theorem lookup {μ : Matching n m} {i : Fin n} {j : Fin m}
    (h : IsMatching μ) (hi : μ i = some j) : partner μ j = some i := by
  cases he : partner μ j with
  | none =>
    unfold partner at he
    have := List.find?_eq_none.mp he i (by simp)
    simp [hi] at this
  | some a => rw [h a i j (found he) hi]

private theorem acceptMatch {μ : Matching n m} (h : IsMatching μ) (i : Fin n) (j : Fin m) :
    IsMatching (acceptInto μ i j) := by
  intro a b k ha hb
  unfold acceptInto at ha hb
  split at ha <;> split at hb <;> grind [IsMatching]

private theorem valid (I : Instance n m) (ω : ValueTable n m) (t : ℕ) :
    IsMatching (alg1Trace I ω t).μ := by
  induction t with
  | zero => simp [alg1Trace, stateAt, State.empty, IsMatching, Matching.empty]
  | succ t ih =>
    unfold alg1Trace at *
    rw [stateAt]
    split
    · exact ih
    · rename_i hs
      unfold step at hs
      split at hs <;> try contradiction
      split at hs <;> try contradiction
      split at hs
      · cases hs; exact ih
      · split at hs
        · cases hs; exact ih
        · cases hs; exact acceptMatch ih _ _

private theorem holds {s : State n m} {i : Fin n} {j : Fin m} {u : ℝ}
    (hu : ∀ j i, I.U j i = u) (hv : IsMatching s.μ) (hm : s.μ i = some j)
    (hl : LikesPos I ω s.Z j i) : (u : WithBot ℝ) < posVal I ω s.Z s.μ j := by
  have h := hl.2
  rw [hu] at h
  simp [posVal, lookup hv hm, uZ, hl.1, h]

private theorem persist {s s' : State n m} {e : StepInfo n m} {i : Fin n} {j : Fin m} {u : ℝ}
    (hu : ∀ j i, I.U j i = u) (hv : IsMatching s.μ) (hm : s.μ i = some j)
    (hl : LikesPos I ω s.Z j i) (hs : step I ω s = some (e, s')) :
    ∃ a, s'.μ a = some j ∧ LikesPos I ω s'.Z j a := by
  unfold step at hs
  split at hs <;> try contradiction
  rename_i a ha
  split at hs <;> try contradiction
  rename_i b hb
  split at hs
  · cases hs
    exact ⟨i, hm, Finset.mem_insert_of_mem hl.1, hl.2⟩
  · split at hs
    · cases hs; exact ⟨i, hm, hl⟩
    · rename_i h
      cases hs
      by_cases he : b = j
      · subst b
        have hp := lt_trans (holds hu hv hm hl) (lt_of_not_ge h)
        have ha' := WithBot.coe_lt_coe.mp hp
        rw [uZ] at ha'
        split at ha'
        · exact ⟨a, by simp [acceptInto], by assumption, by rw [hu]; exact ha'⟩
        · rw [hu] at ha'
          exact (lt_irrefl _ ha').elim
      · have hai : i ≠ a := by
          intro heq
          subst a
          have := (active ha).1
          simp [hm] at this
        exact ⟨i, by simp [acceptInto, hai, hm, Ne.symm he], hl⟩

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.PositionsExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (i : Fin n) (j : Fin m) (hlike : LikeEachOther I ω (alg1Trace I ω t).Z i j)
    (hmatch : (alg1Trace I ω t).μ i = some j) :
    ∀ t', t < t' → ∀ i' : Fin n, ¬ Alg1InterviewAt I ω t' i' j := by
  obtain ⟨u, hu⟩ := hI
  have inv : ∀ r, t ≤ r → ∃ a, (alg1Trace I ω r).μ a = some j ∧
      LikesPos I ω (alg1Trace I ω r).Z j a := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact ⟨i, hmatch, hlike.2⟩
    | succ r _ ih =>
      obtain ⟨a, ha, hl⟩ := ih
      unfold alg1Trace
      rw [stateAt]
      split
      · exact ⟨a, ha, hl⟩
      · rename_i hs
        exact persist hu (valid I ω r) ha hl hs
  intro t' ht i' h
  obtain ⟨a, ha, hl⟩ := inv (t' - 1) (by omega)
  have hp := holds hu (valid I ω _) ha hl
  obtain ⟨_, _, _, hlt, _⟩ := interviewSpec (getStep h)
  rw [hu] at hlt
  exact hp.asymm hlt
