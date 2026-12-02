-- Prove2me | solution 1 for RAREPricing.Existence.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:38.520762+00:00
-- url     : https://prove2.me/submissions/fe4fca5b-bae8-4c33-8ccf-55844451668e

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Theorems.hex_75.hex_4b.Thm_RAREPricing_Existence_observation_3
import Theorems.hex_9b.hex_d4.Thm_RAREPricing_Existence_observation_4
import Theorems.hex_bc.hex_4c.Thm_RAREPricing_Existence_lemma_2

section
namespace RAREPricing.Dev.Thm1

open RAREPricing.Existence

variable {n m : ℕ}

lemma bmin_le (M : Market n m) (i : Fin n) : M.bmin ≤ M.b i :=
  Finset.inf'_le _ (Finset.mem_univ i)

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

lemma nu_beta_le (M : Market n m) (s : Setting) : nu M s * beta M s ≤ M.totalBudget := by
  cases s
  · simp [nu, beta]
  · simp only [nu, beta, Market.totalBudget]
    have : ∑ _i : Fin n, M.bmin ≤ ∑ i, M.b i := Finset.sum_le_sum (fun i _ => bmin_le M i)
    simpa using this

lemma beta_le_B (M : Market n m) (s : Setting) : beta M s ≤ M.totalBudget := by
  have h1 := nu_beta_le M s
  have h2 := nu_pos M s
  have h3 : 1 ≤ nu M s := by
    cases s
    · simp [nu]
    · have := M.one_le_n
      simp only [nu]; exact_mod_cast this
  have := beta_pos M s
  nlinarith

lemma kappa_pos (M : Market n m) (s : Setting) : 0 < kappa M s := by
  unfold kappa
  exact div_pos (B_pos M) (mul_pos (nu_pos M s) (beta_pos M s))

lemma kappa_mul (M : Market n m) (s : Setting) :
    kappa M s * (nu M s * beta M s) = M.totalBudget := by
  unfold kappa
  have := (mul_pos (nu_pos M s) (beta_pos M s)).ne'
  rw [div_mul_cancel₀ _ this]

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

lemma totalRevA_mono (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p q : Fin m → ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) :
    totalRevA A p ≤ totalRevA A q :=
  observation_3 M s p q hp (hp.trans hpq) (Finset.sum_le_sum fun i _ => hpq i)
    (A p) (hA p hp) (A q) (hA q (hp.trans hpq))

end RAREPricing.Dev.Lem3

namespace RAREPricing.Existence

open RAREPricing.Dev.Lem3 RAREPricing.Dev.Thm1

end RAREPricing.Existence
end

section
namespace RAREPricing.Existence

open RAREPricing.Dev.Lem3 RAREPricing.Dev.Thm1

theorem chk_lemma_7 {n m : ℕ} (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsContinuousAllocationRule M s A)
    (ρ σ L : Fin m → ℝ) (hsec : ∀ k, IsSecurityPair M s k (ρ k) (σ k))
    (hover : ∀ k, IsOverpricingBound M s k (ρ k) (σ k) (L k))
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s))
    (j : Fin m) (hpj : beta M s * ρ j / M.totalBudget ≤ p j)
    (qj : ℝ) (hqj : L j < qj) :
    ∃ r : Fin m → ℝ, (∀ k, k ≠ j → p k ≤ r k ∧ r k ≤ M.totalBudget) ∧
      revA A j (Function.update r j qj) < nu M s * p j ∧
      ∀ k, k ≠ j → nu M s * p k ≤ revA A k (Function.update r j qj) := by
  classical
  have hAr := hA.1
  have hβ := beta_pos M s
  have hν := nu_pos M s
  have hB := B_pos M
  have hνβ : 0 < nu M s * beta M s := mul_pos hν hβ
  have hκm := kappa_mul M s
  have hκ := kappa_pos M s
  have hp0 : 0 ≤ p := fun j => hp.1 j
  have hρ : 0 < ρ j := (hsec j).1
  have hLB : M.totalBudget ≤ L j := (le_max_left _ _).trans (hover j).1
  have hβB := beta_le_B M s
  have hpjpos : 0 < p j := lt_of_lt_of_le (div_pos (mul_pos hβ hρ) hB) hpj
  have hpk : ∀ k, k ≠ j → p k < M.totalBudget := by
    intro k hk
    have : p k + p j ≤ beta M s := by
      rw [← hp.2]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := p) (s := {k, j}) (t := Finset.univ)
        (Finset.subset_univ _) (fun i _ _ => hp0 i)
      rwa [Finset.sum_pair hk] at this
    linarith
  have hTp := totalRevA_eq M s A hAr p hp
  let ι := {k : Fin m // k ≠ j}
  let Q : (ι → ℝ) → (Fin m → ℝ) := fun x k => if h : k = j then qj else x ⟨k, h⟩
  have hQcont : Continuous Q := by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · simp only [Q, dif_pos h]; exact continuous_const
    · simp only [Q, dif_neg h]; exact continuous_apply _
  have hQj : ∀ x, Q x j = qj := fun x => by simp [Q]
  have hQk : ∀ x k (h : k ≠ j), Q x k = x ⟨k, h⟩ := fun x k h => by simp [Q, h]
  have hne : Nonempty ι := by
    have h2 := M.two_le_m
    by_cases h0 : j = ⟨0, by omega⟩
    · exact ⟨⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, fun h => h0 h.symm⟩⟩
  have : Nonempty ι := hne
  let ℓ : ι → ℝ := fun k => p k.1
  let h : ι → ℝ := fun _ => M.totalBudget
  have hℓh : ∀ k, ℓ k < h k := fun k => hpk k.1 k.2
  have hQmem : ∀ x ∈ upperFaces ℓ h, p ≤ Q x := by
    intro x hx k
    by_cases hk : k = j
    · subst hk; rw [hQj]; linarith [hp.1 k, hpjpos, (show p k ≤ beta M s from by
        rw [← hp.2]; exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ k))]
    · rw [hQk x k hk]; exact hx.1.1 ⟨k, hk⟩
  have hQnn : ∀ x ∈ upperFaces ℓ h, 0 ≤ Q x := fun x hx => hp0.trans (hQmem x hx)
  have hTQ : ∀ x ∈ upperFaces ℓ h, nu M s * beta M s ≤ totalRevA A (Q x) := by
    intro x hx
    rw [← hTp]; exact totalRevA_mono M s A hAr p _ hp0 (hQmem x hx)
  have hRj : ∀ x ∈ upperFaces ℓ h, revA A j (Q x) < nu M s * p j := by
    intro x hx
    obtain ⟨hxb, i, hi⟩ := hx
    have hmem : x ∈ upperFaces ℓ h := ⟨hxb, i, hi⟩
    have hb := (hover j).2 (Q x) (hQnn x hmem) (A (Q x)) (hAr _ (hQnn x hmem)) (by rw [hQj]; exact hqj)
      (by
        intro k hk
        rw [hQk x k hk]; exact hxb.2 ⟨k, hk⟩)
      ⟨i.1, i.2, by rw [hQk x i.1 i.2]; exact hi⟩
    have h1 : ρ j / (2 * kappa M s) < ρ j / kappa M s := by
      apply div_lt_div_of_pos_left hρ hκ; linarith
    have h2 : ρ j / kappa M s ≤ nu M s * p j := by
      have : ρ j / kappa M s = nu M s * (beta M s * ρ j / M.totalBudget) := by
        rw [← hκm]; field_simp
      rw [this]; gcongr
    exact lt_of_le_of_lt hb (lt_of_lt_of_le h1 h2)
  let g : ι → (ι → ℝ) → ℝ := fun k x => revA A k.1 (Q x) - nu M s * p k.1
  have hg_cont : ∀ k, ContinuousOn (g k) (upperFaces ℓ h) := by
    intro k
    apply ContinuousOn.sub
    · exact (continuousOn_revA A hA.2 k.1).comp hQcont.continuousOn (fun x hx => hQnn x hx)
    · exact continuousOn_const
  have hg_tot : ∀ x ∈ upperFaces ℓ h, 0 ≤ ∑ k, g k x := by
    intro x hx
    have e1 := Fintype.sum_eq_add_sum_subtype_ne (fun k => revA A k (Q x)) j
    have e2 := Fintype.sum_eq_add_sum_subtype_ne (fun k => nu M s * p k) j
    have e3 : ∑ k, nu M s * p k = nu M s * beta M s := by rw [← Finset.mul_sum, hp.2]
    have e4 : ∑ k, revA A k (Q x) = totalRevA A (Q x) := rfl
    have := hRj x hx
    have := hTQ x hx
    simp only [g, Finset.sum_sub_distrib]
    linarith
  have hg_low : ∀ x ∈ upperFaces ℓ h, ∀ k, x k = ℓ k → g k x ≤ 0 := by
    intro x hx k hxk
    have hqk : Q x k.1 = p k.1 := by rw [hQk x k.1 k.2]; exact hxk
    have h1 := revA_le M s A hAr (Q x) (hQnn x hx) k.1
    rw [hqk] at h1
    simp only [g]; linarith
  obtain ⟨x, hx, hgx⟩ := RAREPricing.Existence.lemma_2 ℓ h hℓh g hg_cont hg_tot hg_low
  have hup : Function.update (Q x) j qj = Q x := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [hQj]
    · simp [Function.update_of_ne hk]
  refine ⟨Q x, fun k hk => ⟨hQmem x hx k, ?_⟩, ?_, ?_⟩
  · rw [hQk x k hk]; exact hx.1.2 ⟨k, hk⟩
  · rw [hup]; exact hRj x hx
  · intro k hk
    rw [hup]
    have := hgx ⟨k, hk⟩
    simp only [g] at this
    linarith

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_lemma_7 := @RAREPricing.Existence.chk_lemma_7
