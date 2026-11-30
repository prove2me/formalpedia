-- Prove2me | solution 1 for HouseAllocLT.LowerBound.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:28.997829+00:00
-- url     : https://prove2.me/submissions/aa02809d-7c84-4879-acfa-264b034b21b3

import Theorems.hex_09.hex_5d.Thm_HouseAllocLT_LowerBound_lemma_3_1

open scoped BigOperators
open Classical

namespace HouseAllocLT.LowerBound.AuxL32
open HouseAllocLT.LowerBound

lemma marginal_nonneg {n m : ℕ} (φ : Mechanism n m) (R : Profile n m) (i : Fin n) (a : Fin m) :
    0 ≤ marginal φ R i a :=
  Finset.sum_nonneg (fun μ _ => by split_ifs <;> first | exact φ.nonneg _ _ | exact le_rfl)

lemma agent_sum_le {n m : ℕ} (φ : Mechanism n m) (R : Profile n m) (i : Fin n) :
    ∑ a, marginal φ R i a ≤ 1 := by
  unfold marginal
  rw [Finset.sum_comm]
  calc ∑ μ, ∑ a, (if (i, a) ∈ μ then φ.prob R μ else 0) ≤ ∑ μ, φ.prob R μ := by
        apply Finset.sum_le_sum
        intro μ _
        by_cases h0 : φ.prob R μ = 0
        · simp [h0]
        have hμ := φ.supported R μ h0
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter (fun a => (i, a) ∈ μ)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have := hμ.2.1 _ ha _ hb rfl
          simpa using this
        calc ((Finset.univ.filter (fun a => (i, a) ∈ μ)).card : ℝ) * φ.prob R μ
            ≤ 1 * φ.prob R μ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (φ.nonneg _ _)
          _ = φ.prob R μ := one_mul _
    _ = 1 := φ.total R

lemma object_sum_le {n m : ℕ} (φ : Mechanism n m) (R : Profile n m) (a : Fin m) :
    ∑ i, marginal φ R i a ≤ 1 := by
  unfold marginal
  rw [Finset.sum_comm]
  calc ∑ μ, ∑ i, (if (i, a) ∈ μ then φ.prob R μ else 0) ≤ ∑ μ, φ.prob R μ := by
        apply Finset.sum_le_sum
        intro μ _
        by_cases h0 : φ.prob R μ = 0
        · simp [h0]
        have hμ := φ.supported R μ h0
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter (fun i => (i, a) ∈ μ)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro i hi k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
          have := hμ.2.2 _ hi _ hk rfl
          simpa using this
        calc ((Finset.univ.filter (fun i => (i, a) ∈ μ)).card : ℝ) * φ.prob R μ
            ≤ 1 * φ.prob R μ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (φ.nonneg _ _)
          _ = φ.prob R μ := one_mul _
    _ = 1 := φ.total R

lemma expectedSize_eq {n m : ℕ} (φ : Mechanism n m) (R : Profile n m) :
    expectedSize φ R = ∑ i, ∑ a, marginal φ R i a := by
  unfold expectedSize marginal
  have hc : ∀ μ : Assignment n m,
      (μ.card : ℝ) = ∑ e : Fin n × Fin m, if e ∈ μ then (1 : ℝ) else 0 := by
    intro μ
    rw [Finset.sum_boole]
    congr 2
    ext e; simp
  simp_rw [hc, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm, Fintype.sum_prod_type]

lemma sum_update_swap {n : ℕ} (i : Fin n) (F : (Fin n → Fin n) → ℝ) :
    ∑ ℓ, ∑ c, F (Function.update ℓ i c) = (n : ℝ) * ∑ ℓ, F ℓ := by
  rw [← Fintype.sum_prod_type' (f := fun ℓ c => F (Function.update ℓ i c))]
  let e : (Fin n → Fin n) × Fin n → (Fin n → Fin n) × Fin n :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have he : Function.Involutive e := by
    intro p
    obtain ⟨ℓ, c⟩ := p
    simp [e]
  rw [Fintype.sum_bijective e he.bijective (fun p => F (Function.update p.1 i p.2))
    (fun p => F p.1) (fun p => rfl)]
  rw [Fintype.sum_prod_type' (f := fun ℓ (_ : Fin n) => F ℓ)]
  simp [Finset.sum_const, Finset.mul_sum]

lemma card_ge {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun c : Fin n => j ≤ c)).card = n - j.val := by
  rw [show Finset.univ.filter (fun c : Fin n => j ≤ c) = Finset.Ici j by ext; simp]
  exact Fin.card_Ici j

/-- averaging an indicator of `j ≤ ℓ i` against a function ignoring coordinate `i`. -/
lemma avg_indicator {n : ℕ} (i j : Fin n) (g : (Fin n → Fin n) → ℝ)
    (hg : ∀ ℓ c, g (Function.update ℓ i c) = g ℓ) :
    (n : ℝ) * ∑ ℓ, (if j ≤ ℓ i then g ℓ else 0) = ((n - j.val : ℕ) : ℝ) * ∑ ℓ, g ℓ := by
  rw [← sum_update_swap i]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  simp only [Function.update_self, hg]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_ge]

lemma prefixProfile_update {n : ℕ} (ℓ : Fin n → Fin n) (i c : Fin n) (X : Preference n) :
    Function.update (prefixProfile (Function.update ℓ i c)) i X =
      Function.update (prefixProfile ℓ) i X := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h, prefixProfile]

lemma profileAverage_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Fin n) → ℝ) :
    profileAverage (fun ℓ => ∑ k ∈ s, f k ℓ) = ∑ k ∈ s, profileAverage (f k) := by
  unfold profileAverage
  rw [Finset.sum_comm, Finset.sum_div]

lemma profileAverage_le_one {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Fin n) → ℝ) (hf : ∀ ℓ, f ℓ ≤ 1) :
    profileAverage f ≤ 1 := by
  unfold profileAverage
  have hpos : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [div_le_one hpos]
  calc ∑ ℓ, f ℓ ≤ ∑ _ℓ : Fin n → Fin n, (1 : ℝ) := Finset.sum_le_sum (fun ℓ _ => hf ℓ)
    _ = (n : ℝ) ^ n := by simp

lemma profileAverage_nonneg {n : ℕ} (f : (Fin n → Fin n) → ℝ) (hf : ∀ ℓ, 0 ≤ f ℓ) :
    0 ≤ profileAverage f := by
  unfold profileAverage
  exact div_nonneg (Finset.sum_nonneg (fun ℓ _ => hf ℓ)) (by positivity)

end HouseAllocLT.LowerBound.AuxL32

open HouseAllocLT.LowerBound HouseAllocLT.LowerBound.AuxL32 in
theorem solution {n : ℕ} (hn : 1 ≤ n) (φ : Mechanism n n)
    (hφ : IsLTOn φ (prefixDomain n)) :
    ∃ x : Fin n → ℝ,
      (∀ j, 0 ≤ x j ∧ x j ≤ 1 / ((n - j.val : ℕ) : ℝ)) ∧
      (∑ j, x j) ≤ 1 ∧
      profileAverage (fun ℓ => expectedSize φ (prefixProfile ℓ)) =
        ∑ j, ((n - j.val : ℕ) : ℝ) * x j := by
  set full : Fin n := ⟨n - 1, by omega⟩ with hfull
  set M : (Fin n → Fin n) → Fin n → Fin n → ℝ := fun ℓ i j =>
    marginal φ (Function.update (prefixProfile ℓ) i (prefixList full)) i j with hM
  set xi : Fin n → Fin n → ℝ := fun i j => profileAverage (fun ℓ => M ℓ i j) with hxi
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  -- per-profile identity
  have hF4 : ∀ ℓ i j, marginal φ (prefixProfile ℓ) i j = if j ≤ ℓ i then M ℓ i j else 0 := by
    intro ℓ i j
    split_ifs with hj
    · have hP : ∀ k, k ≠ i → prefixProfile ℓ k ∈ prefixDomain n :=
        fun k _ => Set.mem_range_self _
      have h1 := lemma_3_1 hn φ hφ i (prefixProfile ℓ) hP j (ℓ i) full hj
        (by show j.val ≤ n - 1; have := j.isLt; omega)
      have hself : Function.update (prefixProfile ℓ) i (prefixList (ℓ i)) = prefixProfile ℓ := by
        funext k
        by_cases h : k = i
        · subst h; simp [prefixProfile]
        · simp [Function.update_of_ne h]
      rw [hself] at h1
      exact h1
    · unfold marginal
      refine Finset.sum_eq_zero (fun μ _ => ?_)
      split_ifs with hmem
      · by_contra h0
        have hμ := φ.supported _ μ h0
        obtain ⟨k, hk, hkm⟩ := (hμ.1 _ hmem).1
        simp only [prefixProfile, prefixList, Finset.mem_filter, Finset.mem_univ,
          true_and] at hk hkm
        apply hj
        show j.val ≤ (ℓ i).val
        omega
      · rfl
  have hMinv : ∀ i j ℓ c, M (Function.update ℓ i c) i j = M ℓ i j := by
    intro i j ℓ c
    simp only [hM, prefixProfile_update]
  -- averaged identity
  have hF6 : ∀ i j, profileAverage (fun ℓ => marginal φ (prefixProfile ℓ) i j) =
      ((n - j.val : ℕ) : ℝ) / n * xi i j := by
    intro i j
    simp only [hF4, hxi]
    unfold profileAverage
    have := avg_indicator i j (fun ℓ => M ℓ i j) (fun ℓ c => hMinv i j ℓ c)
    field_simp
    linear_combination this
  refine ⟨fun j => (1 / (n : ℝ)) * ∑ i, xi i j, fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ =>
      profileAverage_nonneg _ (fun ℓ => marginal_nonneg _ _ _ _)))
  · have hjpos : (0 : ℝ) < ((n - j.val : ℕ) : ℝ) := by
      have := j.isLt
      exact_mod_cast (by omega : 0 < n - j.val)
    rw [le_div_iff₀ hjpos]
    have hobj : ∑ i, profileAverage (fun ℓ => marginal φ (prefixProfile ℓ) i j) ≤ 1 := by
      rw [← profileAverage_sum]
      exact profileAverage_le_one hn _ (fun ℓ => object_sum_le _ _ _)
    simp only [hF6] at hobj
    rw [← Finset.mul_sum] at hobj
    show 1 / (n : ℝ) * (∑ i, xi i j) * ((n - j.val : ℕ) : ℝ) ≤ 1
    calc 1 / (n : ℝ) * (∑ i, xi i j) * ((n - j.val : ℕ) : ℝ)
        = ((n - j.val : ℕ) : ℝ) / n * ∑ i, xi i j := by
          ring
      _ ≤ 1 := hobj
  · have hag : ∀ i, ∑ j, xi i j ≤ 1 := by
      intro i
      simp only [hxi]
      rw [← profileAverage_sum]
      exact profileAverage_le_one hn _ (fun ℓ => agent_sum_le _ _ _)
    calc ∑ j, 1 / (n : ℝ) * ∑ i, xi i j = 1 / (n : ℝ) * ∑ i, ∑ j, xi i j := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hag i)) (by positivity)
      _ = 1 := by simp; field_simp
  · simp_rw [expectedSize_eq]
    rw [profileAverage_sum]
    simp_rw [profileAverage_sum, hF6]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
