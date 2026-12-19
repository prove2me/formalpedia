-- Prove2me | solution 1 for NnsRay5.planar_vectors_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:05:49.304632+00:00
-- url     : https://prove2.me/submissions/b8a4f64b-0190-4fbd-a93a-0db511c5714e

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

private lemma helper_bound (t : ℝ) (ht : 0 ≤ t) (u v r : Fin 5 → ℝ)
    (hr : ∀ j, 2 ≤ r j)
    (hv : ∀ j, 0 ≤ v j)
    (huv : ∀ j, u j ^ 2 + v j ^ 2 = r j ^ 2)
    (hsumr : ∑ j, r j = 10 + t)
    (hUV : (∑ j, u j) ^ 2 + (∑ j, v j) ^ 2 = t ^ 2)
    (S : Finset (Fin 5)) (hScard : 3 ≤ S.card) (hSu : ∀ j ∈ S, 0 ≤ u j) :
    1 ≤ t := by
  by_contra hlt
  push Not at hlt
  set U := ∑ j, u j
  set V := ∑ j, v j
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun j _ => hv j)
  have hVle : V ≤ t := by
    have h1 : V ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg U, hUV]
    nlinarith
  have hvle1 : ∀ j, v j ≤ 1 := by
    intro j
    have : v j ≤ V := Finset.single_le_sum (fun i _ => hv i) (Finset.mem_univ j)
    linarith
  have huS : ∀ j ∈ S, r j - v j ^ 2 / 2 ≤ u j := by
    intro j hj
    have hrj : 2 ≤ r j := hr j
    have hvj0 : 0 ≤ v j := hv j
    have hvj1 : v j ≤ 1 := hvle1 j
    have huj0 : 0 ≤ u j := hSu j hj
    have hsq : (r j - v j ^ 2 / 2) ^ 2 ≤ u j ^ 2 := by
      have hv2 : v j ^ 2 ≤ 1 := by nlinarith
      have hv4 : v j ^ 4 ≤ v j ^ 2 := by nlinarith [sq_nonneg (v j)]
      have huvj := huv j
      nlinarith
    nlinarith
  have huSc : ∀ j ∈ Sᶜ, -r j ≤ u j := by
    intro j _
    have hrj : 2 ≤ r j := hr j
    have huvj := huv j
    nlinarith [sq_nonneg (v j)]
  have hsum_split : U = (∑ j ∈ S, u j) + (∑ j ∈ Sᶜ, u j) := by
    simpa [U] using (Finset.sum_add_sum_compl S u).symm
  have hsumr_split : 10 + t = (∑ j ∈ S, r j) + (∑ j ∈ Sᶜ, r j) := by
    simpa [hsumr] using (Finset.sum_add_sum_compl S r).symm
  have hSr : (6 : ℝ) ≤ ∑ j ∈ S, r j := by
    have h1 : (∑ _j ∈ S, (2 : ℝ)) ≤ ∑ j ∈ S, r j := Finset.sum_le_sum (fun j _ => hr j)
    have h2 : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hScard
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hSv2 : ∑ j ∈ S, v j ^ 2 ≤ V ^ 2 := by
    have h1 : ∑ j ∈ S, v j ^ 2 ≤ (∑ j ∈ S, v j) ^ 2 := by
      exact Finset.sum_sq_le_sq_sum_of_nonneg (s := S) (f := v) (fun j _ => hv j)
    have h2 : ∑ j ∈ S, v j ≤ V := Finset.sum_le_univ_sum_of_nonneg hv
    have h3 : 0 ≤ ∑ j ∈ S, v j := Finset.sum_nonneg (fun j _ => hv j)
    nlinarith
  have hUge : 2 - t - V ^ 2 / 2 ≤ U := by
    have h1 : ∑ j ∈ S, (r j - v j ^ 2 / 2) ≤ ∑ j ∈ S, u j := Finset.sum_le_sum huS
    have h2 : ∑ j ∈ Sᶜ, (-r j) ≤ ∑ j ∈ Sᶜ, u j := Finset.sum_le_sum huSc
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h1
    rw [Finset.sum_neg_distrib] at h2
    linarith
  have hpos : 0 < 1 - V ^ 2 / 2 := by nlinarith
  have hUgt : 1 - V ^ 2 / 2 < U := by linarith
  have hsq : (1 - V ^ 2 / 2) ^ 2 < U ^ 2 := by nlinarith
  have hU2 : U ^ 2 < 1 - V ^ 2 := by nlinarith
  nlinarith [sq_nonneg (V ^ 2)]

theorem _root_.solution (t : ℝ) (ht : 0 ≤ t) (a c : Fin 5 → ℝ)
    (h1 : ∑ i, a i ^ 2 = 5 + t) (h2 : ∑ i, c i ^ 2 = 5) (h3 : ∑ i, a i * c i = 0)
    (hnn : ∀ i j, i ≠ j → 0 ≤ a i * a j + c i * c j) (hd : ∀ i, 2 ≤ a i ^ 2 + c i ^ 2) :
    1 ≤ t := by
  have hnn_all : ∀ i j, 0 ≤ a i * a j + c i * c j := by
    intro i j
    by_cases h : i = j
    · subst h; linarith [hd i]
    · exact hnn i j h
  set r0 := Real.sqrt (a 0 ^ 2 + c 0 ^ 2)
  have hr0_sq : r0 ^ 2 = a 0 ^ 2 + c 0 ^ 2 := Real.sq_sqrt (by linarith [hd 0])
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (by linarith [hd 0])
  let p : Fin 5 → ℝ := fun i => (a 0 * a i + c 0 * c i) / r0
  let q : Fin 5 → ℝ := fun i => (-c 0 * a i + a 0 * c i) / r0
  have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (hnn_all 0 i) hr0_pos.le
  have hp_zero_pos : 0 < p 0 := by
    dsimp [p]
    apply div_pos _ hr0_pos
    linarith [hd 0]
  have hcross : ∀ i j, p i * q j - q i * p j = a i * c j - c i * a j := by
    intro i j
    dsimp [p, q]
    have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
    field_simp
    rw [hr0_sq]; ring
  have hex : ∃ i0 : Fin 5, ∀ j, 0 ≤ a i0 * c j - c i0 * a j := by
    by_cases hneg : ∃ i : Fin 5, p i = 0 ∧ q i < 0
    · obtain ⟨i0, hpi0, hqi0⟩ := hneg
      refine ⟨i0, fun j => ?_⟩
      rw [← hcross i0 j, hpi0]
      nlinarith [hp0 j]
    · push Not at hneg
      let S : Finset (Fin 5) := Finset.univ.filter (fun i => 0 < p i)
      have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hp_zero_pos⟩⟩
      obtain ⟨i0, hi0S, hi0min⟩ := Finset.exists_min_image S (fun i => q i / p i) hS
      have hpi0 : 0 < p i0 := (Finset.mem_filter.mp hi0S).2
      refine ⟨i0, fun j => ?_⟩
      rw [← hcross i0 j]
      by_cases hpj : 0 < p j
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpj⟩
        have hle : q i0 / p i0 ≤ q j / p j := hi0min j hjS
        have hmul : q i0 * p j ≤ q j * p i0 := by
          have := (div_le_div_iff₀ hpi0 hpj).mp hle
          linarith
        linarith
      · have hpj0 : p j = 0 := le_antisymm (not_lt.mp hpj) (hp0 j)
        have hqj0 : 0 ≤ q j := hneg j hpj0
        rw [hpj0]
        nlinarith
  obtain ⟨i0, hi0⟩ := hex
  set ri := Real.sqrt (a i0 ^ 2 + c i0 ^ 2)
  have hri_sq : ri ^ 2 = a i0 ^ 2 + c i0 ^ 2 := Real.sq_sqrt (by linarith [hd i0])
  have hri_pos : 0 < ri := Real.sqrt_pos.mpr (by linarith [hd i0])
  set α := a i0 / ri
  set β := c i0 / ri
  have hab : α ^ 2 + β ^ 2 = 1 := by
    dsimp [α, β]
    have hri_ne : ri ≠ 0 := ne_of_gt hri_pos
    field_simp
    linarith [hri_sq]
  let x : Fin 5 → ℝ := fun j => α * a j + β * c j
  let y : Fin 5 → ℝ := fun j => -β * a j + α * c j
  have hx0 : ∀ j, 0 ≤ x j := by
    intro j
    have : x j = (a i0 * a j + c i0 * c j) / ri := by dsimp [x, α, β]; ring
    rw [this]
    exact div_nonneg (hnn_all i0 j) hri_pos.le
  have hy0 : ∀ j, 0 ≤ y j := by
    intro j
    have : y j = (a i0 * c j - c i0 * a j) / ri := by dsimp [y, α, β]; ring
    rw [this]
    exact div_nonneg (hi0 j) hri_pos.le
  let u : Fin 5 → ℝ := fun j => x j ^ 2 - y j ^ 2
  let v : Fin 5 → ℝ := fun j => 2 * x j * y j
  let r : Fin 5 → ℝ := fun j => x j ^ 2 + y j ^ 2
  have hr_eq : ∀ j, r j = a j ^ 2 + c j ^ 2 := by
    intro j
    dsimp [r, x, y]
    calc
      (α * a j + β * c j) ^ 2 + (-β * a j + α * c j) ^ 2
        = (α ^ 2 + β ^ 2) * (a j ^ 2 + c j ^ 2) := by ring
      _ = a j ^ 2 + c j ^ 2 := by rw [hab, one_mul]
  have hr : ∀ j, 2 ≤ r j := fun j => by rw [hr_eq j]; exact hd j
  have hv : ∀ j, 0 ≤ v j := fun j => by dsimp [v]; exact mul_nonneg (mul_nonneg (by norm_num) (hx0 j)) (hy0 j)
  have huv : ∀ j, u j ^ 2 + v j ^ 2 = r j ^ 2 := fun j => by dsimp [u, v, r]; ring
  have hsumr : ∑ j, r j = 10 + t := by
    have : ∑ j, r j = (∑ j, a j ^ 2) + (∑ j, c j ^ 2) := by
      simp_rw [hr_eq, Finset.sum_add_distrib]
    linarith
  have hU_eq : ∑ j, u j = (α ^ 2 - β ^ 2) * t := by
    have hpt : ∀ j, u j = (α ^ 2 - β ^ 2) * (a j ^ 2 - c j ^ 2) + 4 * α * β * (a j * c j) := by
      intro j; dsimp [u, x, y]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h1, h2, h3]; ring
  have hV_eq : ∑ j, v j = -2 * α * β * t := by
    have hpt : ∀ j, v j = -2 * α * β * (a j ^ 2 - c j ^ 2) + 2 * (α ^ 2 - β ^ 2) * (a j * c j) := by
      intro j; dsimp [v, x, y]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h1, h2, h3]; ring
  have hUV : (∑ j, u j) ^ 2 + (∑ j, v j) ^ 2 = t ^ 2 := by
    rw [hU_eq, hV_eq]
    calc
      ((α ^ 2 - β ^ 2) * t) ^ 2 + (-2 * α * β * t) ^ 2
        = (α ^ 2 + β ^ 2) ^ 2 * t ^ 2 := by ring
      _ = t ^ 2 := by rw [hab]; ring
  let P : Finset (Fin 5) := Finset.univ.filter (fun j => 0 ≤ u j)
  let N : Finset (Fin 5) := Finset.univ.filter (fun j => ¬ 0 ≤ u j)
  have hPN : P.card + N.card = 5 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (p := fun j => 0 ≤ u j)
    simpa [P, N] using this
  by_cases hP : 3 ≤ P.card
  · exact helper_bound t ht u v r hr hv huv hsumr hUV P hP (fun j hj => (Finset.mem_filter.mp hj).2)
  · have hN : 3 ≤ N.card := by omega
    have hUV' : (∑ j, (-u j)) ^ 2 + (∑ j, v j) ^ 2 = t ^ 2 := by
      rw [Finset.sum_neg_distrib, neg_sq]; exact hUV
    exact helper_bound t ht (fun j => -u j) v r hr hv (fun j => by rw [neg_sq]; exact huv j)
      hsumr hUV' N hN (fun j hj => by linarith [not_le.mp (Finset.mem_filter.mp hj).2])
