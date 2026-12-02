-- Prove2me | solution 1 for RAREPricing.Existence.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:38.578183+00:00
-- url     : https://prove2.me/submissions/ae9c292f-691a-405b-a1a8-db90453b6abb

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Theorems.hex_75.hex_4b.Thm_RAREPricing_Existence_observation_3
import Theorems.hex_9b.hex_d4.Thm_RAREPricing_Existence_observation_4
import Theorems.hex_bc.hex_4c.Thm_RAREPricing_Existence_lemma_2

section
namespace RAREPricing.Dev.Thm1

open RAREPricing.Existence

variable {n m : ℕ}

lemma bmin_pos (M : Market n m) : 0 < M.bmin := by
  unfold Market.bmin
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩ :
    (Finset.univ : Finset (Fin n)).Nonempty) M.b
  rw [hi]; exact M.b_pos i

lemma B_pos (M : Market n m) : 0 < M.totalBudget := by
  unfold Market.totalBudget
  exact Finset.sum_pos (fun i _ => M.b_pos i) ⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩

lemma nu_pos (M : Market n m) (s : Setting) : 0 < nu M s := by
  cases s
  · simp [nu]
  · have := M.one_le_n
    simp only [nu]; exact_mod_cast this

lemma beta_pos (M : Market n m) (s : Setting) : 0 < beta M s := by
  cases s
  · exact B_pos M
  · exact bmin_pos M

lemma totalRevA_eq (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) :
    totalRevA A p = nu M s * beta M s := by
  have hp0 : 0 ≤ p := fun j => hp.1 j
  have h := (observation_4 M s p hp0 (A p) (hA p hp0)).2.1 (by rw [hp.2])
  unfold totalRevA totalRevenue
  have : ∀ j, revenue p (A p) j = nu M s * p j := h.2
  simp_rw [this]
  rw [← Finset.mul_sum, hp.2]

lemma revA_eq (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) (j : Fin m) :
    revA A j p = nu M s * p j := by
  have hp0 : 0 ≤ p := fun j => hp.1 j
  exact ((observation_4 M s p hp0 (A p) (hA p hp0)).2.1 (by rw [hp.2])).2 j

lemma revA_le (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : 0 ≤ p) (j : Fin m) :
    revA A j p ≤ nu M s * p j :=
  (observation_4 M s p hp (A p) (hA p hp)).1 j

end RAREPricing.Dev.Thm1

namespace RAREPricing.Existence

open RAREPricing.Dev.Thm1

end RAREPricing.Existence
end

section
namespace RAREPricing.Dev.Lem3

open RAREPricing.Existence RAREPricing.Dev.Thm1

variable {n m : ℕ}

lemma continuousOn_revA (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (hA : ContinuousOn A {p | 0 ≤ p}) (j : Fin m) :
    ContinuousOn (fun q => revA A j q) {p | 0 ≤ p} := by
  unfold revA revenue
  apply ContinuousOn.mul
  · exact (continuous_apply j).continuousOn
  · apply continuousOn_finsetSum
    intro i _
    exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hA

lemma continuousOn_totalRevA (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (hA : ContinuousOn A {p | 0 ≤ p}) :
    ContinuousOn (fun q => totalRevA A q) {p | 0 ≤ p} := by
  unfold totalRevA totalRevenue
  apply continuousOn_finsetSum
  intro j _
  exact continuousOn_revA A hA j

lemma totalRevA_mono (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p q : Fin m → ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) :
    totalRevA A p ≤ totalRevA A q :=
  observation_3 M s p q hp (hp.trans hpq) (Finset.sum_le_sum fun i _ => hpq i)
    (A p) (hA p hp) (A q) (hA q (hp.trans hpq))

lemma sum_revA (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (q : Fin m → ℝ) :
    ∑ j, revA A j q = totalRevA A q := rfl

end RAREPricing.Dev.Lem3

namespace RAREPricing.Existence

open RAREPricing.Dev.Lem3 RAREPricing.Dev.Thm1

theorem chk_lemma_3 {n m : ℕ} (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsContinuousAllocationRule M s A)
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s))
    (z : Fin m → ℝ) (hz_pos : ∀ j, 0 < p j → p j < z j) (hz_zero : ∀ j, p j = 0 → z j = 0) :
    ∃ q : Fin m → ℝ,
      (∀ j, p j ≤ q j ∧ q j ≤ z j) ∧
      (∃ i, 0 < p i ∧ q i = z i) ∧
      (totalRevA A p ≤ totalRevA A q ∧ totalRevA A p = nu M s * beta M s) ∧
      (∀ j, revA A j q / totalRevA A q = p j / beta M s ∧
        p j / beta M s = revA A j p / totalRevA A p) := by
  classical
  have hAr := hA.1
  have hβ := beta_pos M s
  have hν := nu_pos M s
  have hνβ : 0 < nu M s * beta M s := mul_pos hν hβ
  have hp0 : 0 ≤ p := fun j => hp.1 j
  have hTp := totalRevA_eq M s A hAr p hp
  have hRp := revA_eq M s A hAr p hp
  let ι := {j : Fin m // 0 < p j}
  let Q : (ι → ℝ) → (Fin m → ℝ) := fun x j => if h : 0 < p j then x ⟨j, h⟩ else p j
  have hQcont : Continuous Q := by
    apply continuous_pi
    intro j
    by_cases h : 0 < p j
    · simp only [Q, dif_pos h]; exact continuous_apply _
    · simp only [Q, dif_neg h]; exact continuous_const
  have hQpos : ∀ x j (h : 0 < p j), Q x j = x ⟨j, h⟩ := fun x j h => by simp [Q, h]
  have hQzero : ∀ x j, p j = 0 → Q x j = p j := fun x j h => by simp [Q, h]
  -- nonempty
  have hne : Nonempty ι := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have : ∀ j, p j = 0 := fun j => by
      by_contra h
      exact hcon.false ⟨j, lt_of_le_of_ne (hp0 j) (Ne.symm h)⟩
    have hs : ∑ j, p j = 0 := Finset.sum_eq_zero fun j _ => this j
    linarith [hp.2]
  have : Nonempty ι := hne
  let ℓ : ι → ℝ := fun j => p j.1
  let h : ι → ℝ := fun j => z j.1
  have hℓh : ∀ j, ℓ j < h j := fun j => hz_pos j.1 j.2
  have hQmem : ∀ x ∈ upperFaces ℓ h, p ≤ Q x ∧ Q x ≤ z := by
    intro x hx
    constructor
    · intro j
      by_cases hj : 0 < p j
      · rw [hQpos x j hj]; exact hx.1.1 ⟨j, hj⟩
      · have : p j = 0 := le_antisymm (not_lt.1 hj) (hp0 j)
        rw [hQzero x j this]
    · intro j
      by_cases hj : 0 < p j
      · rw [hQpos x j hj]; exact hx.1.2 ⟨j, hj⟩
      · have : p j = 0 := le_antisymm (not_lt.1 hj) (hp0 j)
        rw [hQzero x j this, this, hz_zero j this]
  have hQnn : ∀ x ∈ upperFaces ℓ h, 0 ≤ Q x := fun x hx => hp0.trans (hQmem x hx).1
  have hTQ : ∀ x ∈ upperFaces ℓ h, nu M s * beta M s ≤ totalRevA A (Q x) := by
    intro x hx
    rw [← hTp]; exact totalRevA_mono M s A hAr p _ hp0 (hQmem x hx).1
  have hRzero : ∀ x j, p j = 0 → revA A j (Q x) = 0 := by
    intro x j hj
    unfold revA revenue
    rw [hQzero x j hj, hj]; simp
  let g : ι → (ι → ℝ) → ℝ := fun j x => revA A j.1 (Q x) / totalRevA A (Q x) - p j.1 / beta M s
  have hcontA : ContinuousOn (fun x => A (Q x)) (upperFaces ℓ h) :=
    hA.2.comp hQcont.continuousOn (fun x hx => hQnn x hx)
  have hg_cont : ∀ j, ContinuousOn (g j) (upperFaces ℓ h) := by
    intro j
    apply ContinuousOn.sub
    · apply ContinuousOn.div
      · exact (continuousOn_revA A hA.2 j.1).comp hQcont.continuousOn (fun x hx => hQnn x hx)
      · exact (continuousOn_totalRevA A hA.2).comp hQcont.continuousOn (fun x hx => hQnn x hx)
      · intro x hx; exact (lt_of_lt_of_le hνβ (hTQ x hx)).ne'
    · exact continuousOn_const
  have hsumR : ∀ x, ∑ j : ι, revA A j.1 (Q x) = totalRevA A (Q x) := by
    intro x
    rw [← sum_revA]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j => 0 < p j)) (by simp) (fun j => revA A j (Q x))]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have : p j = 0 := by
      simp at hj
      exact le_antisymm hj (hp0 j)
    exact hRzero x j this
  have hsumP : ∑ j : ι, p j.1 / beta M s = 1 := by
    rw [← Finset.sum_div]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j => 0 < p j)) (by simp) (fun j => p j)]
    have : ∑ j ∈ Finset.univ.filter (fun j => 0 < p j), p j = beta M s := by
      rw [← hp.2]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      simp at hj
      exact le_antisymm hj (hp0 j)
    rw [this, div_self hβ.ne']
  have hsum0 : ∀ x ∈ upperFaces ℓ h, ∑ j, g j x = 0 := by
    intro x hx
    have hT := (lt_of_lt_of_le hνβ (hTQ x hx)).ne'
    simp only [g, Finset.sum_sub_distrib, hsumP]
    rw [← Finset.sum_div, hsumR, div_self hT]; simp
  have hg_low : ∀ x ∈ upperFaces ℓ h, ∀ j, x j = ℓ j → g j x ≤ 0 := by
    intro x hx j hxj
    have hqj : Q x j.1 = p j.1 := by rw [hQpos x j.1 j.2]; exact hxj
    have h1 := revA_le M s A hAr (Q x) (hQnn x hx) j.1
    rw [hqj] at h1
    have hT := hTQ x hx
    simp only [g]
    rw [sub_nonpos, div_le_div_iff₀ (lt_of_lt_of_le hνβ hT) hβ]
    have hpj := hp0 j.1
    calc revA A j.1 (Q x) * beta M s ≤ nu M s * p j.1 * beta M s := by gcongr
      _ = p j.1 * (nu M s * beta M s) := by ring
      _ ≤ p j.1 * totalRevA A (Q x) := by gcongr
  obtain ⟨x, hx, hgx⟩ := RAREPricing.Existence.lemma_2 ℓ h hℓh g hg_cont
    (fun x hx => (hsum0 x hx).ge) hg_low
  have hg0 : ∀ j, g j x = 0 := by
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hgx j)).1 (hsum0 x hx) j (Finset.mem_univ j)
    exact this
  obtain ⟨hxb, i, hi⟩ := hx
  refine ⟨Q x, fun j => ⟨(hQmem x ⟨hxb, i, hi⟩).1 j, (hQmem x ⟨hxb, i, hi⟩).2 j⟩, ⟨i.1, i.2, ?_⟩,
    ⟨?_, hTp⟩, ?_⟩
  · rw [hQpos x i.1 i.2]; exact hi
  · exact totalRevA_mono M s A hAr p _ hp0 (hQmem x ⟨hxb, i, hi⟩).1
  · intro j
    constructor
    · by_cases hj : 0 < p j
      · have := hg0 ⟨j, hj⟩
        simp only [g] at this
        linarith
      · have hj0 : p j = 0 := le_antisymm (not_lt.1 hj) (hp0 j)
        rw [hRzero x j hj0, hj0]; simp
    · rw [hRp j, hTp]
      field_simp

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_lemma_3 := @RAREPricing.Existence.chk_lemma_3
