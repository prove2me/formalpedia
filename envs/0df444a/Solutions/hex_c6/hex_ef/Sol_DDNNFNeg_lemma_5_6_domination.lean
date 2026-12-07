-- Prove2me | solution 1 for DDNNFNeg.lemma_5_6_domination
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:29:43.640038+00:00
-- url     : https://prove2.me/submissions/a50b543c-a931-45e7-b238-16441b66db08

import Mathlib

namespace CCDom

/-- binomial tail -/
noncomputable def S (p : ℝ) (k t : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc t k, (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)

def cnt {k : ℕ} (ω : Fin k → Bool) : ℕ := ∑ i, if ω i = true then 1 else 0

lemma cnt_eq {k : ℕ} (ω : Fin k → Bool) :
    cnt ω = (Finset.univ.filter (fun i => ω i = true)).card := by
  unfold cnt
  rw [Finset.card_filter]

lemma S_zero (p : ℝ) (k : ℕ) : S p k 0 = 1 := by
  have h := add_pow p (1 - p) k
  have e : Finset.Icc 0 k = Finset.range (k + 1) := by ext x; simp
  unfold S
  rw [e]
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)
      = ∑ j ∈ Finset.range (k + 1), p ^ j * (1 - p) ^ (k - j) * (k.choose j : ℝ) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ = (p + (1 - p)) ^ k := h.symm
    _ = 1 := by simp

lemma S_zero_succ (p : ℝ) (t : ℕ) : S p 0 (t + 1) = 0 := by
  unfold S
  rw [Finset.Icc_eq_empty (by omega)]
  simp

lemma f_rec (p : ℝ) (k j : ℕ) :
    ((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k + 1 - (j + 1)) =
      (1 - p) * ((k.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - (j + 1))) +
        p * ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) := by
  rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
  push_cast
  by_cases h : j + 1 ≤ k
  · have : k - j = (k - (j + 1)) + 1 := by omega
    rw [this]
    ring
  · have : k.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]
    push_cast
    ring

lemma S_succ (p : ℝ) (k t : ℕ) :
    S p (k + 1) (t + 1) = (1 - p) * S p k (t + 1) + p * S p k t := by
  have h1 : S p (k + 1) (t + 1) =
      ∑ j ∈ Finset.Icc t k,
        ((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k + 1 - (j + 1)) := by
    unfold S
    refine Finset.sum_nbij' (fun j => j - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro j hj; simp
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have : j - 1 + 1 = j := by omega
      rw [this]
  have h2 : S p k (t + 1) =
      ∑ j ∈ Finset.Icc t k, (k.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - (j + 1)) := by
    unfold S
    have e : Finset.Icc t k = insert k (Finset.Icc t k) ∨ True := Or.inr trivial
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj hne
      simp only [Finset.mem_Icc] at hj ⊢
      refine ⟨by omega, ?_⟩
      by_contra hc
      apply hne
      have : k.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [this]; simp
    · intro a _ _ b _ _ h; omega
    · intro j hj hne
      simp only [Finset.mem_Icc] at hj
      refine ⟨j - 1, ?_, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · have : j - 1 + 1 = j := by omega
        rw [this]; exact hne
      · omega
    · intro j _ _; rfl
  rw [h1, h2]
  unfold S
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => f_rec p k j

lemma sum_snoc {k : ℕ} (F : (Fin (k + 1) → Bool) → ℝ) :
    ∑ ω, F ω = ∑ ω' : Fin k → Bool, (F (Fin.snoc ω' false) + F (Fin.snoc ω' true)) := by
  let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
    { toFun := fun ω => (Fin.init ω, ω (Fin.last k))
      invFun := fun q => Fin.snoc (α := fun _ => Bool) q.1 q.2
      left_inv := fun ω => by simp
      right_inv := fun q => by simp }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  simp [e, add_comm]

lemma cnt_snoc {k : ℕ} (ω' : Fin k → Bool) (b : Bool) :
    cnt (Fin.snoc (α := fun _ => Bool) ω' b) = cnt ω' + if b = true then 1 else 0 := by
  unfold cnt
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma pref_cast {k : ℕ} (i : Fin k) (ω' y : Fin k → Bool) (b c : Bool) :
    (∀ j < Fin.castSucc i, (Fin.snoc (α := fun _ => Bool) ω' b) j =
        (Fin.snoc (α := fun _ => Bool) y c) j) ↔ ∀ j < i, ω' j = y j := by
  constructor
  · intro h j hj
    have := h (Fin.castSucc j) (by simpa using hj)
    simpa using this
  · intro h j hj
    have hjk : j.1 < k := by
      have : j.1 < i.1 := hj
      omega
    obtain ⟨j', rfl⟩ : ∃ j' : Fin k, j = Fin.castSucc j' := ⟨⟨j.1, hjk⟩, rfl⟩
    simpa using h j' (by simpa using hj)

lemma pref_last {k : ℕ} (ω' y : Fin k → Bool) (b c : Bool) :
    (∀ j < Fin.last k, (Fin.snoc (α := fun _ => Bool) ω' b) j =
        (Fin.snoc (α := fun _ => Bool) y c) j) ↔ ω' = y := by
  constructor
  · intro h
    funext j
    have := h (Fin.castSucc j) (Fin.castSucc_lt_last j)
    simpa using this
  · rintro rfl j hj
    have hjk : j.1 < k := hj
    obtain ⟨j', rfl⟩ : ∃ j' : Fin k, j = Fin.castSucc j' := ⟨⟨j.1, hjk⟩, rfl⟩
    simp

theorem main (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∀ (k : ℕ) (w : (Fin k → Bool) → ℝ),
    (∀ ω, 0 ≤ w ω) →
    (∀ (i : Fin k) (y : Fin k → Bool),
      p * ∑ ω : Fin k → Bool, (if ∀ j < i, ω j = y j then w ω else 0) ≤
        ∑ ω : Fin k → Bool, (if (∀ j < i, ω j = y j) ∧ ω i = true then w ω else 0)) →
    ∀ t : ℕ, (∑ ω, w ω) * S p k t ≤ ∑ ω : Fin k → Bool, (if t ≤ cnt ω then w ω else 0) := by
  intro k
  induction k with
  | zero =>
    intro w hw0 _ t
    cases t with
    | zero => simp [S_zero]
    | succ t =>
      rw [S_zero_succ, mul_zero]
      exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hw0]
  | succ k ih =>
    intro w hw0 hcond t
    cases t with
    | zero => simp [S_zero]
    | succ t =>
      set w' : (Fin k → Bool) → ℝ := fun ω' =>
        w (Fin.snoc ω' false) + w (Fin.snoc ω' true) with hw'
      have hw'0 : ∀ ω', 0 ≤ w' ω' := fun ω' => add_nonneg (hw0 _) (hw0 _)
      have hc' : ∀ (i : Fin k) (y : Fin k → Bool),
          p * ∑ ω : Fin k → Bool, (if ∀ j < i, ω j = y j then w' ω else 0) ≤
            ∑ ω : Fin k → Bool, (if (∀ j < i, ω j = y j) ∧ ω i = true then w' ω else 0) := by
        intro i y
        have h := hcond (Fin.castSucc i) (Fin.snoc y false)
        rw [sum_snoc, sum_snoc] at h
        simp only [pref_cast, Fin.snoc_castSucc] at h
        convert h using 3 with ω' _ ω' _
        · split_ifs <;> simp [hw']
        · split_ifs <;> simp [hw']
      have hlast : ∀ ω0 : Fin k → Bool, p * w' ω0 ≤ w (Fin.snoc ω0 true) := by
        intro ω0
        have h := hcond (Fin.last k) (Fin.snoc ω0 false)
        rw [sum_snoc, sum_snoc] at h
        simp only [pref_last, Fin.snoc_last] at h
        simpa [hw', Finset.sum_ite_eq', ite_and, Finset.sum_add_distrib] using h
      have hM : ∑ ω, w ω = ∑ ω', w' ω' := sum_snoc w
      have i1 := ih w' hw'0 hc' (t + 1)
      have i2 := ih w' hw'0 hc' t
      rw [hM, S_succ, sum_snoc]
      simp only [cnt_snoc]
      have hq : 0 ≤ 1 - p := by linarith
      calc (∑ ω', w' ω') * ((1 - p) * S p k (t + 1) + p * S p k t)
          = (1 - p) * ((∑ ω', w' ω') * S p k (t + 1)) + p * ((∑ ω', w' ω') * S p k t) := by ring
        _ ≤ (1 - p) * (∑ ω : Fin k → Bool, (if t + 1 ≤ cnt ω then w' ω else 0)) +
              p * (∑ ω : Fin k → Bool, (if t ≤ cnt ω then w' ω else 0)) :=
            add_le_add (mul_le_mul_of_nonneg_left i1 hq) (mul_le_mul_of_nonneg_left i2 hp0)
        _ = ∑ ω : Fin k → Bool, ((1 - p) * (if t + 1 ≤ cnt ω then w' ω else 0) +
              p * (if t ≤ cnt ω then w' ω else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun ω' _ => ?_
            have hl := hlast ω'
            have a0 := hw0 (Fin.snoc ω' false)
            have a1 := hw0 (Fin.snoc ω' true)
            have hl' : p * (w (Fin.snoc ω' false) + w (Fin.snoc ω' true)) ≤
                w (Fin.snoc ω' true) := hl
            have hid : (1 - p) * (w (Fin.snoc ω' false) + w (Fin.snoc ω' true)) +
                p * (w (Fin.snoc ω' false) + w (Fin.snoc ω' true)) =
                w (Fin.snoc ω' false) + w (Fin.snoc ω' true) := by ring
            by_cases h1 : t < cnt ω'
            · have h2 : t ≤ cnt ω' := by omega
              have h3 : t + 1 ≤ cnt ω' := h1
              simp [h1, h2, h3, hw']
              linarith
            · by_cases h2 : t ≤ cnt ω'
              · have h3 : ¬ t + 1 ≤ cnt ω' := h1
                simp [h1, h2, h3, hw']
                linarith
              · have h3 : ¬ t + 1 ≤ cnt ω' := h1
                simp [h1, h2, h3]

end CCDom

theorem solution (k : ℕ) (w : (Fin k → Bool) → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcond : ∀ (i : Fin k) (y : Fin k → Bool),
      p * ∑ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => ∀ j < i, ω j = y j), w ω ≤
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => (∀ j < i, ω j = y j) ∧ ω i = true), w ω)
    (t : ℕ) :
    ∑ j ∈ Finset.Icc t k, (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) ≤
      ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin k → Bool => t ≤ (Finset.univ.filter (fun i => ω i = true)).card), w ω := by
  have h := CCDom.main p hp0 hp1 k w hw0
    (by intro i y; have := hcond i y; simpa only [Finset.sum_filter] using this) t
  rw [hw1, one_mul] at h
  rw [Finset.sum_filter]
  simp only [CCDom.S] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
  rw [CCDom.cnt_eq]
