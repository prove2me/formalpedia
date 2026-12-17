-- Prove2me | solution 1 for OptCorrEqEFG.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:16:31.83682+00:00
-- url     : https://prove2.me/submissions/cf2cba06-08bc-42e9-9fec-7cbde6853569

import Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame

open OptCorrEqEFG
variable (Φ : DNFQBF)
private abbrev PairOf := (Fin Φ.n → Bool) × Fin Φ.m
private abbrev Assign := Fin Φ.n → Bool

private structure ProofSubtree (k : ℕ) (θ : Assign Φ) (P : Finset (PairOf Φ)) : Prop where
  nonempty : P.Nonempty
  valid : ∀ p ∈ P, Φ.Sat p.1 p.2
  agree : ∀ p ∈ P, ∀ j : Fin Φ.n, j.val < k → p.1 j = θ j
  branch : ∀ i : Fin Φ.n, k ≤ i.val → Φ.univ i = true → ∀ p ∈ P,
    ∃ q ∈ P, Φ.AgreeBelow p.1 q.1 i ∧ q.1 i = !(p.1 i)
  unique : ∀ i : Fin Φ.n, k ≤ i.val → Φ.univ i = false → ∀ p ∈ P, ∀ q ∈ P,
    Φ.AgreeBelow p.1 q.1 i → q.1 i = p.1 i

private theorem descend (k : ℕ) (θ : Assign Φ) (he : Φ.evalFrom k θ) :
    ∃ P, ProofSubtree Φ k θ P := by
  classical
  rw [DNFQBF.evalFrom] at he
  split at he
  next hk =>
    let i : Fin Φ.n := ⟨k,hk⟩
    let upd := Function.update θ i
    have keep (b) (P) (ht : ProofSubtree Φ (k+1) (upd b) P) (p) (hp : p ∈ P)
        (j : Fin Φ.n) (hj : j.val < k) : p.1 j = θ j := by
      have hn : j ≠ i := by intro h; subst j; exact (Nat.lt_irrefl k) hj
      simpa [upd, hn] using ht.agree p hp j (by omega)
    have bit (b) (P) (ht : ProofSubtree Φ (k+1) (upd b) P) (p) (hp : p ∈ P) :
        p.1 i = b := by simpa [upd] using ht.agree p hp i (Nat.lt_succ_self k)
    split at he
    next hu =>
      obtain ⟨P,hP⟩ : ∃ P, ProofSubtree Φ (k+1) (upd false) P := descend (k+1) _ (he false)
      obtain ⟨Q,hQ⟩ : ∃ Q, ProofSubtree Φ (k+1) (upd true) Q := descend (k+1) _ (he true)
      have past (p) (hp : p ∈ P) (q) (hq : q ∈ Q) : Φ.AgreeBelow p.1 q.1 i :=
        fun j hj => (keep _ _ hP _ hp j hj).trans (keep _ _ hQ _ hq j hj).symm
      refine ⟨P ∪ Q, hP.nonempty.mono Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
      · intro p hp
        exact (Finset.mem_union.mp hp).elim (hP.valid p) (hQ.valid p)
      · intro p hp j hj
        exact (Finset.mem_union.mp hp).elim (fun h => keep _ _ hP _ h j hj)
          (fun h => keep _ _ hQ _ h j hj)
      · intro j hj huj p hp
        by_cases hji : j = i
        · subst j
          rcases Finset.mem_union.mp hp with hp | hp
          · obtain ⟨q,hq⟩ := hQ.nonempty
            exact ⟨q, Finset.mem_union_right _ hq, past _ hp _ hq, by simp [bit _ _ hP _ hp,bit _ _ hQ _ hq]⟩
          · obtain ⟨q,hq⟩ := hP.nonempty
            exact ⟨q, Finset.mem_union_left _ hq, fun l hl => (past _ hq _ hp l hl).symm, by simp [bit _ _ hP _ hq,bit _ _ hQ _ hp]⟩
        · have hj' : k+1 ≤ j.val := by have : j.val ≠ k := fun e => hji (Fin.ext e); omega
          rcases Finset.mem_union.mp hp with hp | hp
          · obtain ⟨q,hq,h⟩ := hP.branch j hj' huj p hp
            exact ⟨q, Finset.mem_union_left _ hq, h⟩
          · obtain ⟨q,hq,h⟩ := hQ.branch j hj' huj p hp
            exact ⟨q, Finset.mem_union_right _ hq, h⟩
      · intro j hj hjf p hp q hq ha
        have hij : i < j := by
          change k < j.val
          by_contra! hn
          have ej : j = i := Fin.ext (by dsimp [i]; omega)
          subst j; simp_all [i]
        have hb := ha i hij
        rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
        · exact hP.unique j hij hjf p hp q hq ha
        · simp [bit _ _ hP _ hp,bit _ _ hQ _ hq] at hb
        · simp [bit _ _ hQ _ hp,bit _ _ hP _ hq] at hb
        · exact hQ.unique j hij hjf p hp q hq ha
    next hu =>
      obtain ⟨b,hb⟩ := he
      obtain ⟨P,hP⟩ : ∃ P, ProofSubtree Φ (k+1) (upd b) P := descend (k+1) _ hb
      refine ⟨P,hP.nonempty,hP.valid,keep _ _ hP,?_,?_⟩
      · intro j hj hjt
        have hn : j.val ≠ k := by intro e; have ej : j = i := Fin.ext e; subst j; exact hu hjt
        exact hP.branch j (by omega) hjt
      · intro j hj hjf p hp q hq ha
        by_cases e : j.val = k
        · have ej : j = i := Fin.ext e
          subst j; exact (bit _ _ hP _ hq).trans (bit _ _ hP _ hp).symm
        · exact hP.unique j (by omega) hjf p hp q hq ha
  next hk =>
    obtain ⟨t,ht⟩ := he
    refine ⟨{(θ,t)}, ?_⟩
    constructor <;> simp_all [Finset.Nonempty]
    all_goals intro i hi; have := i.isLt; omega
termination_by Φ.n - k

private theorem ascend {P : Finset (PairOf Φ)} (hP : Φ.IsExplicitProof P)
    (k : ℕ) (θ : Assign Φ) (p : PairOf Φ) (hp : p ∈ P)
    (ha : ∀ j : Fin Φ.n, j.val < k → p.1 j = θ j) : Φ.evalFrom k θ := by
  rw [DNFQBF.evalFrom]
  split
  next hk =>
    let i : Fin Φ.n := ⟨k,hk⟩
    have nextStep (b : Bool) (q : PairOf Φ) (hq : q ∈ P) (hb : q.1 i = b)
        (he : Φ.AgreeBelow p.1 q.1 i) : Φ.evalFrom (k+1) (Function.update θ i b) := by
      apply ascend hP _ _ q hq
      intro j hj
      by_cases h : j = i
      · subst j; simpa using hb
      · have hne : j.val ≠ k := fun e => h (Fin.ext e)
        have hj' : j.val < k := by omega
        simpa [h] using (he j hj').symm.trans (ha j hj')
    split
    next hu =>
      intro b
      by_cases h : p.1 i = b
      · exact nextStep b p hp h (fun _ _ => rfl)
      · obtain ⟨q,hq,he,hb⟩ := hP.univ_closed i hu p hp
        exact nextStep b q hq (by rw [hb]; revert h; cases p.1 i <;> cases b <;> decide) he
    next => exact ⟨p.1 i,nextStep _ p hp rfl (fun _ _ => rfl)⟩
  next hk =>
    have e : p.1 = θ := funext fun j => ha j (by have := j.isLt; omega)
    exact ⟨p.2,e ▸ hP.valid p hp⟩
termination_by Φ.n - k

theorem solution (Φ : DNFQBF) : Φ.IsTrue ↔ ∃ P, Φ.IsExplicitProof P ∧ Φ.IsMinimal P := by
  constructor
  · intro h
    obtain ⟨P,hP⟩ := descend Φ 0 _ h
    exact ⟨P, ⟨hP.nonempty,hP.valid,fun i => hP.branch i (Nat.zero_le _)⟩,
      fun i => hP.unique i (Nat.zero_le _)⟩
  · rintro ⟨P,hP,-⟩
    obtain ⟨p,hp⟩ := hP.nonempty
    exact ascend Φ hP 0 _ p hp (fun j hj => (Nat.not_lt_zero _ hj).elim)
