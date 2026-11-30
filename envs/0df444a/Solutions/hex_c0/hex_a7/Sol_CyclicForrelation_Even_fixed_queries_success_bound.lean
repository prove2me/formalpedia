-- Prove2me | solution 1 for CyclicForrelation.Even.fixed_queries_success_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:16:01.960055+00:00
-- url     : https://prove2.me/submissions/4e65c4b2-68d1-443c-9cdd-2c1b6ba4e135

import Theorems.hex_56.hex_b1.Thm_CyclicForrelation_Even_mask_flip_bijection
import Theorems.hex_70.hex_46.Thm_CyclicForrelation_Even_collision_count_bound
import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

open CyclicForrelation.Even

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε1 : ε < 1) (q : ℕ)
    (L : List (Fin (2 * m) × Cube n)) (hL : L.length ≤ q) (g : List Bool → ℝ) :
    (((Finset.univ.filter (fun s : MultiShiftSeed n m =>
        |g (L.map (fun p => constructionTwo s p.1 p.2)) - signValue s.2.2| ≤ ε)).card : ℕ) : ℝ) ≤
      (1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
        (Fintype.card (MultiShiftSeed n m) : ℝ) := by
  classical
  let ind : MultiShiftSeed n m → ℝ := fun s =>
    if |g (L.map (fun p => constructionTwo s p.1 p.2)) - signValue s.2.2| ≤ ε then 1 else 0
  have hcard : (((Finset.univ.filter (fun s : MultiShiftSeed n m =>
        |g (L.map (fun p => constructionTwo s p.1 p.2)) - signValue s.2.2| ≤ ε)).card : ℕ) : ℝ) =
      ∑ s, ind s := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hcard]
  let Mt : (Fin (m - 1) → Cube n) → ℝ := fun t =>
    (((Finset.univ.filter (fun y : Cube n =>
        (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
        ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ)
  have hMt := collision_count_bound n m hm q L hL
  have hMt' : ∑ t, Mt t ≤ ((q : ℝ) / m) ^ m := hMt
  set K : ℝ := (Fintype.card (Fin (m - 1) → Cube n → Bool) : ℝ) with hK
  -- at most one sign is compatible with a given estimate
  have hone : ∀ G : ℝ, ∑ σ : Bool, (if |G - signValue σ| ≤ ε then (1 : ℝ) else 0) ≤ 1 := by
    intro G
    rw [Fintype.sum_bool]
    have st : signValue true = -1 := by simp [signValue]
    have sf : signValue false = 1 := by simp [signValue]
    rw [st, sf]
    by_cases h1 : |G - -1| ≤ ε <;> by_cases h2 : |G - 1| ≤ ε <;>
      simp only [h1, h2, if_true, if_false] <;> try norm_num
    rw [abs_le] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hper : ∀ t : Fin (m - 1) → Cube n,
      ∑ A : Fin (m - 1) → Cube n → Bool, ∑ σ : Bool, ind (t, A, σ) ≤ K * (1 + Mt t) := by
    intro t
    have hMt0 : 0 ≤ Mt t := by positivity
    by_cases h0 : Mt t = 0
    · have hempty : ∀ y : Cube n, ¬ ((⟨2 * m - 1, by omega⟩, y) ∈ L ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L) := by
        intro y hy
        have hc : (Finset.univ.filter (fun y : Cube n =>
            (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card = 0 := by
          have h0' : (((Finset.univ.filter (fun y : Cube n =>
            (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ) = 0 := h0
          exact_mod_cast h0'
        rw [Finset.card_eq_zero] at hc
        have : y ∈ (Finset.univ.filter (fun y : Cube n =>
            (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
        rw [hc] at this
        simp at this
      have hσ : ∀ σ : Bool, ∑ A : Fin (m - 1) → Cube n → Bool, ind (t, A, σ) =
          ∑ A : Fin (m - 1) → Cube n → Bool,
            (if |g (L.map (fun p => plantedTuple t A (fun _ => false) p.1 p.2)) - signValue σ| ≤ ε
              then (1 : ℝ) else 0) := by
        intro σ
        obtain ⟨Φ, hΦ⟩ := mask_flip_bijection n m hm L t (fun _ => σ)
        rw [← Equiv.sum_comp Φ]
        refine Finset.sum_congr rfl (fun A _ => ?_)
        have h1 := hΦ A
        have hB : (fun y : Cube n => if ((⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)
            then (fun _ => σ) y else false) = fun _ => false := by
          funext y
          rw [if_neg (hempty y)]
        rw [hB] at h1
        show (if |g (L.map (fun p => plantedTuple t (Φ A) (fun _ => σ) p.1 p.2)) - signValue σ| ≤ ε
          then (1 : ℝ) else 0) = _
        rw [h1]
      rw [Finset.sum_comm]
      simp only [hσ]
      rw [Finset.sum_comm]
      calc ∑ A : Fin (m - 1) → Cube n → Bool, ∑ σ : Bool,
            (if |g (L.map (fun p => plantedTuple t A (fun _ => false) p.1 p.2)) - signValue σ| ≤ ε
              then (1 : ℝ) else 0)
          ≤ ∑ _A : Fin (m - 1) → Cube n → Bool, (1 : ℝ) :=
            Finset.sum_le_sum (fun A _ => hone _)
        _ = K := by simp [hK]
        _ ≤ K * (1 + Mt t) := by rw [h0]; simp
    · have h1 : 1 ≤ Mt t := by
        have hpos : 0 < Mt t := lt_of_le_of_ne hMt0 (Ne.symm h0)
        have hpos' : (0 : ℝ) < (((Finset.univ.filter (fun y : Cube n =>
            (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ) := hpos
        have : (0 : ℕ) < (Finset.univ.filter (fun y : Cube n =>
            (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card := by
          exact_mod_cast hpos'
        have h1' : (1 : ℝ) ≤ (((Finset.univ.filter (fun y : Cube n =>
            (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ) := by
          exact_mod_cast this
        exact h1'
      have hind : ∀ s, ind s ≤ 1 := by
        intro s
        simp only [ind]
        split_ifs <;> norm_num
      calc ∑ A : Fin (m - 1) → Cube n → Bool, ∑ σ : Bool, ind (t, A, σ)
          ≤ ∑ _A : Fin (m - 1) → Cube n → Bool, ∑ _σ : Bool, (1 : ℝ) :=
            Finset.sum_le_sum (fun A _ => Finset.sum_le_sum (fun σ _ => hind _))
        _ = K * 2 := by simp [hK]
        _ ≤ K * (1 + Mt t) := by
            have hK0 : 0 ≤ K := by positivity
            nlinarith
  have hsum : ∑ s, ind s = ∑ t, ∑ A : Fin (m - 1) → Cube n → Bool, ∑ σ : Bool, ind (t, A, σ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Fintype.sum_prod_type]
  rw [hsum]
  have hP : (Fintype.card (Fin (m - 1) → Cube n) : ℝ) = (cubeSize n : ℝ) ^ (m - 1) := by
    simp [Fintype.card_fun, ZMod.card, cubeSize]
  have hS : (Fintype.card (MultiShiftSeed n m) : ℝ) =
      (cubeSize n : ℝ) ^ (m - 1) * (K * 2) := by
    rw [← hP, hK]
    simp only [MultiShiftSeed, Fintype.card_prod, Fintype.card_bool]
    push_cast
    ring
  have hNpos : (0 : ℝ) < (cubeSize n : ℝ) ^ (m - 1) := by
    have : (0 : ℝ) < (cubeSize n : ℝ) := by
      have h : 0 < cubeSize n := by unfold cubeSize; positivity
      exact_mod_cast h
    positivity
  rw [hS]
  calc ∑ t, ∑ A : Fin (m - 1) → Cube n → Bool, ∑ σ : Bool, ind (t, A, σ)
      ≤ ∑ t : Fin (m - 1) → Cube n, K * (1 + Mt t) := Finset.sum_le_sum (fun t _ => hper t)
    _ = K * ((cubeSize n : ℝ) ^ (m - 1) + ∑ t, Mt t) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hP]
        simp
    _ ≤ K * ((cubeSize n : ℝ) ^ (m - 1) + ((q : ℝ) / m) ^ m) := by
        have hK0 : 0 ≤ K := by positivity
        gcongr
    _ = (1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
          ((cubeSize n : ℝ) ^ (m - 1) * (K * 2)) := by
        field_simp
