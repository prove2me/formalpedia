-- Prove2me | solution 1 for FourColorLinear.rounds_25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T01:23:02.140349+00:00
-- url     : https://prove2.me/submissions/b4a75cf7-2b76-4af1-83cf-c1dd5d627d76

import Mathlib

theorem solution (p : ℝ) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (L : ℕ) :
    (∀ {ι : Type} [DecidableEq ι] (A I : ℕ → Finset ι) (ℓ : ℕ → ι → ℕ),
      (∀ i ∈ A 0, ℓ 0 i ≤ L ∧ 0 < ℓ 0 i) →
      (∀ t, I t ⊆ A t ∧ p * (A t).card ≤ (I t).card ∧ ∀ i ∈ I t, ℓ (t + 1) i < ℓ t i) →
      (∀ t, A (t + 1) = (I t).filter fun i => 0 < ℓ (t + 1) i) →
      A L = ∅ ∧
        p ^ L * (A 0).card ≤
          (((Finset.range L).biUnion fun t =>
            (I t).filter fun i => ℓ (t + 1) i = 0).card : ℝ)) ∧
    ∀ r : ℕ → ℕ, (∀ j, (r (j + 1) : ℝ) ≤ (1 - p ^ L) * r j) →
      (p ^ L = 1 → r 1 = 0) ∧
      (p ^ L < 1 → ∀ j, ⌈Real.logb (1 / (1 - p ^ L)) (r 0)⌉₊ + 1 ≤ j → r j = 0) := by
  constructor
  · intro ι _ A I ℓ h0 hI hA
    have hsub : ∀ t, A (t+1) ⊆ I t := fun t => by
      rw [hA t]; exact Finset.filter_subset _ _
    have hdec : ∀ t, A (t+1) ⊆ A t := fun t => (hsub t).trans (hI t).1
    have hlev : ∀ t, ∀ i ∈ A t, ℓ t i + t ≤ L ∧ 0 < ℓ t i := by
      intro t
      induction t with
      | zero => intro i hi; simpa using h0 i hi
      | succ t ih =>
        intro i hi
        have hi' := hA t ▸ hi
        rw [Finset.mem_filter] at hi'
        have := (hI t).2.2 i hi'.1
        have := ih i ((hI t).1 hi'.1)
        constructor <;> omega
    have hAL : A L = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have := hlev L i hi
      omega
    refine ⟨hAL, ?_⟩
    set ext : ℕ → Finset ι := fun t => (I t).filter fun i => ℓ (t + 1) i = 0 with hext
    have hIsplit : ∀ t, ((I t).card : ℝ) = (A (t+1)).card + (ext t).card := by
      intro t
      have : (I t).card = (A (t+1)).card + (ext t).card := by
        rw [hA t]
        simp only [hext]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro h
            by_cases h' : ℓ (t+1) x = 0
            · exact Or.inr ⟨h, h'⟩
            · exact Or.inl ⟨h, Nat.pos_of_ne_zero h'⟩
          · rintro (h|h) <;> exact h.1
        · rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      exact_mod_cast this
    have hdisj : ∀ t, Disjoint ((Finset.range t).biUnion ext) (ext t) := by
      intro t
      rw [Finset.disjoint_left]
      intro x hx hx2
      rw [Finset.mem_biUnion] at hx
      obtain ⟨s, hs, hxs⟩ := hx
      have hs' := Finset.mem_range.mp hs
      have hxA : ∀ u, s + 1 ≤ u → x ∈ A u → False := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base =>
          intro h
          rw [hA s, Finset.mem_filter] at h
          have := (Finset.mem_filter.mp hxs).2
          omega
        | succ u hu ih => intro h; exact ih (hdec u h)
      have : x ∈ A t := (hI t).1 (Finset.mem_filter.mp hx2).1
      exact hxA t hs' this
    have key : ∀ t, p ^ t * (A 0).card ≤ (A t).card + (((Finset.range t).biUnion ext).card : ℝ) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := (hI t).2.1
        have h2 := hIsplit t
        have h3 : (((Finset.range (t+1)).biUnion ext).card : ℝ) = ((Finset.range t).biUnion ext).card + (ext t).card := by
          rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
          rw [Finset.card_union_of_disjoint (hdisj t)]
          push_cast; ring
        rw [h3]
        have hu : (0:ℝ) ≤ (((Finset.range t).biUnion ext).card : ℝ) := Nat.cast_nonneg _
        have hpt : 0 ≤ (((Finset.range t).biUnion ext).card : ℝ) * (1 - p) := mul_nonneg hu (by linarith)
        calc p ^ (t+1) * (A 0).card = p * (p ^ t * (A 0).card) := by ring
          _ ≤ p * ((A t).card + (((Finset.range t).biUnion ext).card : ℝ)) := by gcongr
          _ ≤ _ := by nlinarith
    have := key L
    rw [hAL] at this
    simpa using this
  · intro r hr
    have hq0 : 0 < p ^ L := pow_pos hp₀ L
    constructor
    · intro h1
      have := hr 0
      rw [h1] at this
      simp at this
      exact this
    · intro hlt j hj
      have hq1 : 0 < 1 - p ^ L := by linarith
      have hgeom : ∀ j, (r j : ℝ) ≤ (1 - p ^ L) ^ j * r 0 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          calc (r (j+1) : ℝ) ≤ (1 - p ^ L) * r j := hr j
            _ ≤ (1 - p ^ L) * ((1 - p ^ L) ^ j * r 0) := by gcongr
            _ = _ := by ring
      by_cases h0 : r 0 = 0
      · have := hgeom j
        rw [h0] at this
        simp at this
        exact this
      · have hr0 : (0:ℝ) < r 0 := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hb : 1 < 1 / (1 - p ^ L) := by
          rw [lt_div_iff₀ hq1]; linarith
        have hlog : Real.logb (1 / (1 - p ^ L)) (r 0) < j := by
          have := Nat.le_ceil (Real.logb (1 / (1 - p ^ L)) (r 0))
          have h2 : (⌈Real.logb (1 / (1 - p ^ L)) (r 0)⌉₊ : ℝ) + 1 ≤ j := by exact_mod_cast hj
          linarith
        have hlt2 : (r 0 : ℝ) < (1 / (1 - p ^ L)) ^ (j:ℝ) := by
          rw [Real.logb_lt_iff_lt_rpow hb hr0] at hlog
          exact hlog
        rw [Real.rpow_natCast, one_div, inv_pow] at hlt2
        have hpos : 0 < (1 - p ^ L) ^ j := pow_pos hq1 j
        have : (1 - p ^ L) ^ j * r 0 < 1 := by
          have := mul_lt_mul_of_pos_left hlt2 hpos
          rwa [mul_inv_cancel₀ hpos.ne'] at this
        have h3 := hgeom j
        have : (r j : ℝ) < 1 := by linarith
        have : r j < 1 := by exact_mod_cast this
        omega
