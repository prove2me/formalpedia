-- Prove2me | solution 1 for InterviewSched.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:16.946481+00:00
-- url     : https://prove2.me/submissions/2d65f983-41b6-4046-97d9-2e810368b3b3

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

private theorem bestSpec (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) {j : Fin m} (hj : (i, j) ∉ s.rej) :
    ∃ b, pickPosition I ω s i = some b ∧ (i, b) ∉ s.rej ∧
      ∀ c, (i, c) ∉ s.rej → vZ I ω s.Z i c ≤ vZ I ω s.Z i b := by
  unfold pickPosition
  generalize hl : List.finRange m = l
  have hmem : ∀ c : Fin m, c ∈ l := by simp [← hl]
  clear hl
  let f := fun (best : Option (Fin m)) (j : Fin m) =>
        if (i, j) ∈ s.rej then best else match best with
        | none => some j
        | some b => if vZ I ω s.Z i b < vZ I ω s.Z i j ∨
            (vZ I ω s.Z i j = vZ I ω s.Z i b ∧ posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b)
          then some j else some b
  suffices h : (l.foldl f none = none ∧ ∀ c ∈ l, (i, c) ∈ s.rej) ∨
      ∃ b, l.foldl f none = some b ∧ (i, b) ∉ s.rej ∧
        ∀ c ∈ l, (i, c) ∉ s.rej → vZ I ω s.Z i c ≤ vZ I ω s.Z i b by
    rcases h with h | ⟨b, hb, hn, hmax⟩
    · exact (hj (h.2 j (hmem j))).elim
    · exact ⟨b, hb, hn, fun c => hmax c (hmem c)⟩
  clear hmem
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [f] at *
    rcases ih with ⟨he, h⟩ | ⟨b, hb, hn, hmax⟩
    · by_cases ha : (i, a) ∈ s.rej
      · left
        rw [if_pos ha, he]
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨trivial, fun c hc => hc.elim (h c) fun heq => heq.symm ▸ ha⟩
      · right
        rw [if_neg ha]
        rw [he]
        refine ⟨a, rfl, ha, ?_⟩
        intro c hc hnr
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact (hnr (h _ hc)).elim
        · exact le_rfl
    · right
      rw [hb]
      by_cases ha : (i, a) ∈ s.rej
      · rw [if_pos ha]
        refine ⟨b, rfl, hn, ?_⟩
        intro c hc hnr
        simp only [List.mem_append, List.mem_singleton] at hc
        exact hmax _ (hc.resolve_right fun h => hnr (h.symm ▸ ha)) hnr
      · rw [if_neg ha]
        dsimp only
        split
        · rename_i h
          have hba : vZ I ω s.Z i b ≤ vZ I ω s.Z i a :=
            h.elim (fun h => h.le) (fun h => h.1.ge)
          refine ⟨a, rfl, ha, ?_⟩
          intro c hc hnr
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact (hmax _ hc hnr).trans hba
          · exact le_rfl
        · rename_i h
          refine ⟨b, rfl, hn, ?_⟩
          intro c hc hnr
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hmax _ hc hnr
          · exact le_of_not_gt fun hlt => h (Or.inl hlt)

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

private theorem nextPick {s s' : State n m} {i : Fin n} {j : Fin m}
    (h : step I ω s = some (⟨i, j, Act.interview⟩, s'))
    (hl : LikesApp I ω s'.Z i j) :
    selectApplicant s' = some i ∧ pickPosition I ω s' i = some j ∧
    posVal I ω s'.Z s'.μ j < (I.U j i : WithBot ℝ) := by
  obtain ⟨hi, hj, hz, hp, rfl⟩ := interviewSpec h
  have ha : IsActive s i := by
    unfold selectApplicant at hi
    simpa using List.find?_some hi
  obtain ⟨c, hc⟩ := ha.2
  obtain ⟨b, hb, hn, hmax⟩ := bestSpec I ω s i hc
  have hbj := Option.some.inj (hb.symm.trans hj)
  subst j
  let s' : State n m := { s with Z := insert (i, b) s.Z }
  obtain ⟨d, hd, hd', hmax'⟩ := bestSpec I ω s' i (j := b) hn
  refine ⟨?_, ?_, ?_⟩
  · rw [← hi]
    unfold selectApplicant
    congr 1
  · suffices d = b by rw [this] at hd; exact hd
    by_contra hne
    have h1 := hmax d hd'
    have h2 := hmax' b hn
    simp [vZ, hz] at h1
    simp [vZ, s', hne] at h2
    exact (hl.2.not_ge (h2.trans h1))
  · dsimp only
    unfold posVal at hp ⊢
    cases hpart : partner s.μ b with
    | none => simp
    | some a =>
      have hm : s.μ a = some b := by
        unfold partner at hpart
        simpa using List.find?_some hpart
      have hne : a ≠ i := by rintro rfl; exact (by have := ha.1; simp [hm] at this)
      simpa [hpart, uZ, hne] using hp

private theorem accepted {s : State n m} {i : Fin n} {j : Fin m}
    (hi : selectApplicant s = some i) (hj : pickPosition I ω s i = some j)
    (hz : (i, j) ∈ s.Z) (hp : posVal I ω s.Z s.μ j < (uZ I ω s.Z j i : WithBot ℝ)) :
    (step I ω s).map Prod.fst = some ⟨i, j, Act.proposalAccepted⟩ := by
  simp [step, hi, hj, hz, hp.not_ge]

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (i : Fin n) (j : Fin m) (ht : Alg1InterviewAt I ω t i j)
    (hlike : LikesApp I ω (alg1Trace I ω t).Z i j) :
    (∃ e, alg1Info I ω (t + 1) = some e ∧ e.app = i ∧ e.pos = j ∧ e.IsProposal) ∧
      (partner (alg1Trace I ω t).μ j = none →
        alg1Info I ω (t + 1) = some ⟨i, j, Act.proposalAccepted⟩) := by
  obtain ⟨hi, hj, _⟩ := nextPick (getStep ht) hlike
  simp only [alg1Info, iterInfo, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  constructor
  · change ∃ e, (step I ω (alg1Trace I ω t)).map Prod.fst = some e ∧ _
    rw [step, hi]
    dsimp only
    rw [hj]
    simp only [hlike.1, not_true_eq_false, false_and, ↓reduceIte]
    split
    · exact ⟨_, rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, rfl, rfl, Or.inr rfl⟩
  · intro h
    apply accepted hi hj hlike.1
    simp [posVal, h]
