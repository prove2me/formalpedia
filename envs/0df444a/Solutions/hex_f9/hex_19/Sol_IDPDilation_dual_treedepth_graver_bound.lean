-- Prove2me | solution 1 for IDPDilation.dual_treedepth_graver_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:29.960187+00:00
-- url     : https://prove2.me/submissions/4876fcdc-f3ae-4834-a758-56e7814a06eb

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Theorems.hex_4d.hex_7e.Thm_IDPDilation_zero_sum_partition
open Matrix
namespace IDPDilation.TDAux
section
variable {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]
def DecF (A : Matrix ρ τ ℤ) (S : Finset ρ) (B : ℤ) (y : τ → ℤ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → τ → ℤ), (∀ l, (∀ i ∈ S, (A *ᵥ g l) i = 0) ∧
    (∀ j, 0 ≤ g l j * y j ∧ |g l j| ≤ |y j|) ∧ ∑ j, |g l j| ≤ B) ∧ ∑ l, g l = y
theorem decF_of_fintype (A : Matrix ρ τ ℤ) (S : Finset ρ) (B : ℤ) (y : τ → ℤ)
    {ι : Type} [Fintype ι] (g : ι → τ → ℤ)
    (hg : ∀ l, (∀ i ∈ S, (A *ᵥ g l) i = 0) ∧ (∀ j, 0 ≤ g l j * y j ∧ |g l j| ≤ |y j|) ∧
      ∑ j, |g l j| ≤ B)
    (hs : ∑ l, g l = y) : DecF A S B y := by
  classical
  refine ⟨Fintype.card ι, fun l => g ((Fintype.equivFin ι).symm l), fun l => hg _, ?_⟩
  rw [← hs]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm g
theorem decF_mono (A : Matrix ρ τ ℤ) (S : Finset ρ) {B B' : ℤ} (hB : B ≤ B') (y : τ → ℤ)
    (h : DecF A S B y) : DecF A S B' y := by
  obtain ⟨k, g, hg, hs⟩ := h
  exact ⟨k, g, fun l => ⟨(hg l).1, (hg l).2.1, (hg l).2.2.trans hB⟩, hs⟩
theorem decF_empty (A : Matrix ρ τ ℤ) (y : τ → ℤ) : DecF A ∅ 1 y := by
  classical
  refine decF_of_fintype A ∅ 1 y (ι := Σ j : τ, Fin (y j).natAbs)
    (fun p => Pi.single p.1 (Int.sign (y p.1))) (fun p => ⟨by simp, fun j => ?_, ?_⟩) ?_
  · have hne : y p.1 ≠ 0 := by
      intro h; have h1 : (p.2 : ℕ) < (y p.1).natAbs := p.2.isLt
      have h2 : (y p.1).natAbs = 0 := by simp [h]
      omega
    by_cases hj : j = p.1
    · subst hj
      simp only [Pi.single_eq_same]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]
        constructor
        · linarith
        · norm_num; omega
      · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]
        constructor
        · linarith
        · norm_num; omega
    · simp [Pi.single_eq_of_ne hj]
  · rw [Finset.sum_eq_single p.1]
    · simp only [Pi.single_eq_same]
      rcases Int.sign_trichotomy (y p.1) with h | h | h <;> rw [h] <;> norm_num
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  · funext j
    rw [Finset.sum_apply, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, nsmul_eq_mul]
      rw [mul_comm]; exact Int.sign_mul_natAbs (y j)
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
theorem decF_split (A : Matrix ρ τ ℤ) (S T : Finset ρ) (B : ℤ)
    (hST : ∀ i ∈ S, ∀ i' ∈ T, ∀ j, A i j = 0 ∨ A i' j = 0)
    (hS : ∀ y : τ → ℤ, (∀ i ∈ S, (A *ᵥ y) i = 0) → DecF A S B y)
    (hT : ∀ y : τ → ℤ, (∀ i ∈ T, (A *ᵥ y) i = 0) → DecF A T B y)
    (y : τ → ℤ) (hy : ∀ i ∈ S ∪ T, (A *ᵥ y) i = 0) : DecF A (S ∪ T) B y := by
  classical
  let P : τ → Prop := fun j => ∃ i ∈ S, A i j ≠ 0
  let π1 : (τ → ℤ) → τ → ℤ := fun v j => if P j then v j else 0
  let π2 : (τ → ℤ) → τ → ℤ := fun v j => if P j then 0 else v j
  have hoffS : ∀ i ∈ S, ∀ j, ¬ P j → A i j = 0 := by
    intro i hi j hj
    by_contra h; exact hj ⟨i, hi, h⟩
  have hoffT : ∀ i' ∈ T, ∀ j, P j → A i' j = 0 := by
    intro i' hi' j ⟨i, hi, h⟩
    rcases hST i hi i' hi' j with h' | h'
    · exact absurd h' h
    · exact h'
  have ha : ∀ v, ∀ i ∈ S, (A *ᵥ π1 v) i = (A *ᵥ v) i := by
    intro v i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j
    · simp only [π1, if_pos hj]
    · simp only [π1, if_neg hj, hoffS i hi j hj, zero_mul, mul_zero]
  have hb : ∀ v, ∀ i ∈ S, (A *ᵥ π2 v) i = 0 := by
    intro v i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : P j
    · simp only [π2, if_pos hj, mul_zero]
    · simp only [π2, if_neg hj, hoffS i hi j hj, zero_mul]
  have hc : ∀ v, ∀ i ∈ T, (A *ᵥ π1 v) i = 0 := by
    intro v i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : P j
    · simp only [π1, if_pos hj, hoffT i hi j hj, zero_mul]
    · simp only [π1, if_neg hj, mul_zero]
  have hd : ∀ v, ∀ i ∈ T, (A *ᵥ π2 v) i = (A *ᵥ v) i := by
    intro v i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j
    · simp only [π2, if_pos hj, hoffT i hi j hj, zero_mul, mul_zero]
    · simp only [π2, if_neg hj]
  obtain ⟨k1, g1, hg1, hs1⟩ := hS (π1 y) (fun i hi => by
    rw [ha y i hi]; exact hy i (Finset.mem_union_left _ hi))
  obtain ⟨k2, g2, hg2, hs2⟩ := hT (π2 y) (fun i hi => by
    rw [hd y i hi]; exact hy i (Finset.mem_union_right _ hi))
  refine decF_of_fintype A (S ∪ T) B y (ι := Fin k1 ⊕ Fin k2)
    (Sum.elim (fun l => π1 (g1 l)) (fun l => π2 (g2 l))) (fun p => ?_) ?_
  · rcases p with l | l
    · simp only [Sum.elim_inl]
      refine ⟨fun i hi => ?_, fun j => ?_, ?_⟩
      · rcases Finset.mem_union.1 hi with hi | hi
        · rw [ha _ i hi]; exact (hg1 l).1 i hi
        · exact hc _ i hi
      · by_cases hj : P j
        · have := (hg1 l).2.1 j
          simp only [π1, if_pos hj] at this ⊢
          exact this
        · simp [π1, if_neg hj]
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hg1 l).2.2
        by_cases hj : P j
        · simp only [π1, if_pos hj, le_refl]
        · simp only [π1, if_neg hj, abs_zero]; exact abs_nonneg _
    · simp only [Sum.elim_inr]
      refine ⟨fun i hi => ?_, fun j => ?_, ?_⟩
      · rcases Finset.mem_union.1 hi with hi | hi
        · exact hb _ i hi
        · rw [hd _ i hi]; exact (hg2 l).1 i hi
      · by_cases hj : P j
        · simp [π2, if_pos hj]
        · have := (hg2 l).2.1 j
          simp only [π2, if_neg hj] at this ⊢
          exact this
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hg2 l).2.2
        by_cases hj : P j
        · simp only [π2, if_pos hj, abs_zero]; exact abs_nonneg _
        · simp only [π2, if_neg hj, le_refl]
  · funext j
    rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 := congrFun hs1 j
    have e2 := congrFun hs2 j
    rw [Finset.sum_apply] at e1 e2
    by_cases hj : P j
    · simp only [π1, π2, if_pos hj] at e1 e2 ⊢
      simp [e1]
    · simp only [π1, π2, if_neg hj] at e1 e2 ⊢
      simp [e2]
theorem sub_conformal {ι : Type} [Fintype ι] (a : ι → ℤ) (c : ℤ)
    (ha : ∀ l, 0 ≤ a l * c ∧ |a l| ≤ |c|) (hs : ∑ l, a l = c) (s : Finset ι) :
    0 ≤ (∑ l ∈ s, a l) * c ∧ |∑ l ∈ s, a l| ≤ |c| := by
  classical
  have hsplit := Finset.sum_add_sum_compl s a
  rw [hs] at hsplit
  rcases le_or_gt 0 c with hc | hc
  · have hal : ∀ l, 0 ≤ a l := by
      intro l
      rcases eq_or_lt_of_le hc with h0 | hpos
      · have := (ha l).2
        rw [← h0, abs_zero] at this
        have := abs_nonneg (a l)
        have : a l = 0 := abs_eq_zero.1 (le_antisymm (by assumption) this)
        omega
      · by_contra h; push_neg at h
        have := mul_neg_of_neg_of_pos h hpos
        linarith [(ha l).1]
    have h1 : 0 ≤ ∑ l ∈ s, a l := Finset.sum_nonneg fun l _ => hal l
    have h2 : 0 ≤ ∑ l ∈ sᶜ, a l := Finset.sum_nonneg fun l _ => hal l
    refine ⟨mul_nonneg h1 hc, ?_⟩
    rw [abs_of_nonneg h1, abs_of_nonneg hc]; linarith
  · have hal : ∀ l, a l ≤ 0 := by
      intro l
      by_contra h; push_neg at h
      have := mul_neg_of_pos_of_neg h hc
      linarith [(ha l).1]
    have h1 : ∑ l ∈ s, a l ≤ 0 := Finset.sum_nonpos fun l _ => hal l
    have h2 : ∑ l ∈ sᶜ, a l ≤ 0 := Finset.sum_nonpos fun l _ => hal l
    refine ⟨mul_nonneg_of_nonpos_of_nonpos h1 hc.le, ?_⟩
    rw [abs_of_nonpos h1, abs_of_neg hc]; linarith
theorem decF_remove (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (S : Finset ρ) (i : ρ) (G : ℕ)
    (hS : ∀ y : τ → ℤ, (∀ i ∈ S, (A *ᵥ y) i = 0) → DecF A S (G : ℤ) y)
    (y : τ → ℤ) (hy : ∀ i' ∈ insert i S, (A *ᵥ y) i' = 0) :
    DecF A (insert i S) (((2 * (Δ * G) + 1) * G : ℕ) : ℤ) y := by
  classical
  obtain ⟨k, g, hg, hs⟩ := hS y (fun i' h => hy i' (Finset.mem_insert_of_mem h))
  let z : Fin k → Fin 1 → ℤ := fun l _ => (A *ᵥ g l) i
  have hz : ∀ l j, |z l j| ≤ ((Δ * G : ℕ) : ℤ) := by
    intro l _
    simp only [z, Matrix.mulVec, dotProduct]
    calc |∑ j, A i j * g l j| ≤ ∑ j, |A i j * g l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (Δ : ℤ) * |g l j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
      _ = (Δ : ℤ) * ∑ j, |g l j| := by rw [Finset.mul_sum]
      _ ≤ (Δ : ℤ) * G := mul_le_mul_of_nonneg_left (hg l).2.2 (by positivity)
      _ = ((Δ * G : ℕ) : ℤ) := by push_cast; ring
  have hmv : ∀ (s : Finset (Fin k)), A *ᵥ (∑ l ∈ s, g l) = ∑ l ∈ s, A *ᵥ g l :=
    fun s => Matrix.mulVec_sum A s g
  have hzs : ∑ l, z l = 0 := by
    funext _
    rw [Finset.sum_apply]
    simp only [z, Pi.zero_apply]
    rw [← Finset.sum_apply, ← hmv, hs]
    exact hy i (Finset.mem_insert_self _ _)
  obtain ⟨c, part, hpart0, hcard⟩ := IDPDilation.zero_sum_partition (Δ * G) z hz hzs
  refine decF_of_fintype A (insert i S) _ y (ι := Fin c)
    (fun m => ∑ l ∈ Finset.univ.filter (fun l => part l = m), g l) (fun m => ?_) ?_
  · refine ⟨fun i' hi' => ?_, fun j => ?_, ?_⟩
    · rw [hmv, Finset.sum_apply]
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      · have := congrFun (hpart0 m) 0
        rw [Finset.sum_apply] at this
        exact this
      · exact Finset.sum_eq_zero fun l _ => (hg l).1 i' hi'
    · have := sub_conformal (fun l => g l j) (y j) (fun l => (hg l).2.1 j)
        (by rw [← Finset.sum_apply, hs]) (Finset.univ.filter (fun l => part l = m))
      rw [Finset.sum_apply]; exact this
    · have hc := hcard m
      simp only [mul_one, pow_one] at hc
      calc ∑ j, |(∑ l ∈ Finset.univ.filter (fun l => part l = m), g l) j|
          ≤ ∑ j, ∑ l ∈ Finset.univ.filter (fun l => part l = m), |g l j| :=
            Finset.sum_le_sum fun j _ => by
              rw [Finset.sum_apply]; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l ∈ Finset.univ.filter (fun l => part l = m), ∑ j, |g l j| := Finset.sum_comm
        _ ≤ ∑ _l ∈ Finset.univ.filter (fun l => part l = m), (G : ℤ) :=
            Finset.sum_le_sum fun l _ => (hg l).2.2
        _ = ((Finset.univ.filter (fun l => part l = m)).card : ℤ) * G := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * (Δ * G) + 1 : ℕ) : ℤ) * G :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = (((2 * (Δ * G) + 1) * G : ℕ) : ℤ) := by push_cast; ring
  · rw [Finset.sum_fiberwise]; exact hs
theorem bound_step (Δ d : ℕ) :
    (2 * (Δ * (2 * Δ + 1) ^ (2 ^ d - 1)) + 1) * (2 * Δ + 1) ^ (2 ^ d - 1) ≤
      (2 * Δ + 1) ^ (2 ^ (d + 1) - 1) := by
  set G := (2 * Δ + 1) ^ (2 ^ d - 1) with hGdef
  have hG : 1 ≤ G := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ (d + 1) - 1 = 1 + (2 ^ d - 1) + (2 ^ d - 1) := by
    have := Nat.one_le_two_pow (n := d); rw [pow_succ]; omega
  rw [h2, pow_add, pow_add, pow_one, ← hGdef]
  have : 2 * (Δ * G) + 1 ≤ (2 * Δ + 1) * G := by nlinarith
  calc _ ≤ (2 * Δ + 1) * G * G := Nat.mul_le_mul_right _ this
    _ = _ := by ring
theorem main (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (d : ℕ) (S : Finset ρ)
    (hS : DualTDLe A d S) : ∀ y : τ → ℤ, (∀ i ∈ S, (A *ᵥ y) i = 0) →
      DecF A S (((2 * Δ + 1) ^ (2 ^ d - 1) : ℕ) : ℤ) y := by
  induction hS with
  | empty d =>
    intro y _
    exact decF_mono A ∅ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) y (decF_empty A y)
  | split d S T _ _ _ hST _ _ ihS ihT =>
    intro y hy
    exact decF_split A S T _ hST ihS ihT y hy
  | remove d S i _ _ ih =>
    intro y hy
    exact decF_mono A _ (by exact_mod_cast bound_step Δ d) y (decF_remove A Δ hA S i _ ih y hy)
end
theorem dual_td_graver {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (d : ℕ) (S : Finset ρ)
    (hS : DualTDLe A d S) (y : τ → ℤ) (hy : ∀ i ∈ S, (A *ᵥ y) i = 0) :
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, (∀ i ∈ S, (A *ᵥ g) i = 0) ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧
        ∑ j, |g j| ≤ (((2 * Δ + 1) ^ (2 ^ d - 1) : ℕ) : ℤ)) ∧ gs.sum = y := by
  obtain ⟨k, g, hg, hs⟩ := main A Δ hA d S hS y hy
  refine ⟨List.ofFn g, fun g' hg' => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hg'
    exact hg l
  · rw [List.sum_ofFn]; exact hs
end IDPDilation.TDAux
open IDPDilation in
theorem solution {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (d : ℕ) (S : Finset ρ)
    (hS : DualTDLe A d S) (y : τ → ℤ) (hy : ∀ i ∈ S, (A *ᵥ y) i = 0) :
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, (∀ i ∈ S, (A *ᵥ g) i = 0) ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧
        ∑ j, |g j| ≤ (((2 * Δ + 1) ^ (2 ^ d - 1) : ℕ) : ℤ)) ∧ gs.sum = y :=
  IDPDilation.TDAux.dual_td_graver A Δ hA d S hS y hy
