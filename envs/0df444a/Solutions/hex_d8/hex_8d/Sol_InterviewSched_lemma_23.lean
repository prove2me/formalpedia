-- Prove2me | solution 1 for InterviewSched.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:17.746082+00:00
-- url     : https://prove2.me/submissions/81688a38-1f22-468d-922e-52852eb130f3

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

private theorem routed {s s' : State n m} {e : StepInfo n m}
    (hs : step I ω s = some (e, s')) :
    selectApplicant s = some e.app ∧ pickPosition I ω s e.app = some e.pos := by
  unfold step at hs
  split at hs <;> try contradiction
  split at hs <;> try contradiction
  split at hs
  · cases hs; exact ⟨by assumption, by assumption⟩
  · split at hs <;> cases hs <;> exact ⟨by assumption, by assumption⟩

private def Pending (I : Instance n m) (ω : ValueTable n m) (s : State n m) : Prop :=
  ∀ i j, LikesApp I ω s.Z i j → (i, j) ∉ s.rej → s.μ i ≠ some j →
    selectApplicant s = some i ∧ pickPosition I ω s i = some j ∧
    posVal I ω s.Z s.μ j < (I.U j i : WithBot ℝ)

private theorem advance {s s' : State n m} {e : StepInfo n m}
    (hv : IsMatching s.μ) (hp : Pending I ω s) (hs : step I ω s = some (e, s')) :
    Pending I ω s' := by
  have he := routed hs
  have ha := (active he.1).1
  have forced (i : Fin n) (j : Fin m) (hl : LikesApp I ω s.Z i j)
      (hr : (i, j) ∉ s.rej) (hm : s.μ i ≠ some j) : i = e.app ∧ j = e.pos := by
    obtain ⟨hi, hj, _⟩ := hp i j hl hr hm
    obtain rfl := Option.some.inj (hi.symm.trans he.1)
    exact ⟨rfl, Option.some.inj (hj.symm.trans he.2)⟩
  unfold step at hs
  split at hs <;> try contradiction
  rename_i a hsel
  split at hs <;> try contradiction
  rename_i b hpick
  split at hs
  · rename_i hcond
    cases hs
    intro i j hl hr hm
    rcases Finset.mem_insert.mp hl.1 with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact nextPick (s := s) (by simp [step, hsel, hpick, hcond]) hl
    · obtain ⟨rfl, rfl⟩ := forced i j ⟨h, hl.2⟩ hr hm
      exact (hcond.1 h).elim
  · split at hs
    · cases hs
      intro i j hl hr hm
      obtain ⟨rfl, rfl⟩ := forced i j hl (fun h => hr (Finset.mem_insert_of_mem h)) hm
      exact (hr (Finset.mem_insert_self _ _)).elim
    · cases hs
      intro i j hl hr hm
      dsimp only at hr hm ha
      have hr' : (i, j) ∉ s.rej := by
        split at hr
        · exact hr
        · exact fun h => hr (Finset.mem_insert_of_mem h)
      by_cases h : s.μ i = some j
      · by_cases hbj : b = j
        · subst b
          rw [lookup hv h] at hr
          exact (hr (Finset.mem_insert_self _ _)).elim
        · have hia : i ≠ a := by rintro rfl; simp [h] at ha
          exact (hm (by simp [acceptInto, hia, h, Ne.symm hbj])).elim
      · obtain ⟨h1, h2⟩ := forced i j hl hr' h
        dsimp only at h1 h2
        subst i j
        exact (hm (by simp [acceptInto])).elim

private theorem pendingTrace (I : Instance n m) (ω : ValueTable n m) (t : ℕ) :
    Pending I ω (alg1Trace I ω t) := by
  induction t with
  | zero => simp [Pending, LikesApp, alg1Trace, stateAt, State.empty]
  | succ t ih =>
    unfold alg1Trace
    rw [stateAt]
    split
    · exact ih
    · rename_i hs; exact advance (valid I ω t) ih hs

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (e : StepInfo n m) (a : Fin n) (he : alg1Info I ω t = some e)
    (hprop : e.IsProposal) (hmatch : partner (alg1Trace I ω (t - 1)).μ e.pos = some a)
    (hlike : LikeEachOther I ω (alg1Trace I ω (t - 1)).Z a e.pos) :
    ¬ LikesApp I ω (alg1Trace I ω (t - 1)).Z e.app e.pos := by
  intro hl
  obtain ⟨hi, hj⟩ := routed (getStep he)
  obtain ⟨hm, c, hc⟩ := active hi
  obtain ⟨b, hb, hn, _⟩ := bestSpec I ω _ e.app hc
  have heq := Option.some.inj (hb.symm.trans hj)
  rw [heq] at hn
  obtain ⟨_, _, hp⟩ := pendingTrace I ω _ _ _ hl hn (by rw [hm]; simp)
  obtain ⟨u, hu⟩ := hI.2
  rw [hu] at hp
  exact (holds hu (valid I ω _) (found hmatch) hlike.2).asymm hp
