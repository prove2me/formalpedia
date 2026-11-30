-- Prove2me | solution 1 for KallMayerSLP.ValueOfInfo.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:43:44.774217+00:00
-- url     : https://prove2.me/submissions/e720bb9a-2711-41b5-a903-6bb1b16f92ac

import Mathlib
import Definitions.hex_c2.hex_76.Def_KallMayerSLP_ValueOfInfo_EV
import Definitions.hex_a8.hex_df.Def_KallMayerSLP_ValueOfInfo_WS
import Theorems.hex_86.hex_eb.Thm_KallMayerSLP_ValueOfInfo_lpValue_jensen

open MeasureTheory Matrix
open KallMayerSLP.ValueOfInfo

lemma KMS23_affine_integral {r : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (hξ : ∀ j, MemLp (fun ξ : Fin r → ℝ => ξ j) 2 μ) (a : ℝ) (b : Fin r → ℝ) :
    Integrable (fun ξ : Fin r → ℝ => a + ∑ j, ξ j * b j) μ ∧
      ∫ ξ, (a + ∑ j, ξ j * b j) ∂μ = a + ∑ j, xiBar μ j * b j := by
  have hi : ∀ j, Integrable (fun ξ : Fin r → ℝ => ξ j * b j) μ :=
    fun j => ((hξ j).integrable one_le_two).mul_const (b j)
  have hs : Integrable (fun ξ : Fin r → ℝ => ∑ j, ξ j * b j) μ :=
    integrable_finsetSum _ fun j _ => hi j
  refine ⟨(integrable_const a).add hs, ?_⟩
  rw [integral_add (integrable_const a) hs, integral_const, integral_finsetSum _ fun j _ => hi j]
  simp only [probReal_univ, one_smul, xiBar]
  congr 1; congr 1; funext j
  exact integral_mul_const _ _

theorem solution {r n₁ m₁ n₂ m₂ : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (hξ : ∀ j, MemLp (fun ξ : Fin r → ℝ => ξ j) 2 μ)
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ) (c : Fin n₁ → ℝ)
    (T : Matrix (Fin m₂) (Fin n₁) ℝ) (W : Matrix (Fin m₂) (Fin n₂) ℝ) (h₀ : Fin m₂ → ℝ)
    (hc : Fin r → Fin m₂ → ℝ) (q : Fin n₂ → ℝ) :
    EV (TwoStageSLP.ofRandomH A b c T W h₀ hc q) μ ≤
      WS (TwoStageSLP.ofRandomH A b c T W h₀ hc q) μ := by
  set P := TwoStageSLP.ofRandomH A b c T W h₀ hc q with hP
  have hT : ∀ ξ, P.T ξ = T := fun ξ => by simp [hP, TwoStageSLP.T, TwoStageSLP.ofRandomH]
  have hW : ∀ ξ, P.W ξ = W := fun ξ => by simp [hP, TwoStageSLP.W, TwoStageSLP.ofRandomH]
  have hq : ∀ ξ, P.q ξ = q := fun ξ => by simp [hP, TwoStageSLP.q, TwoStageSLP.ofRandomH]
  have hh : ∀ ξ i, P.h ξ i = h₀ i + ∑ j, ξ j * hc j i := fun ξ i => by
    simp [hP, TwoStageSLP.h, TwoStageSLP.ofRandomH, Finset.sum_apply]
  set Mb : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ := fromBlocks A 0 T W
  set d : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim c q
  set z : (Fin r → ℝ) → Fin m₁ ⊕ Fin m₂ → ℝ := fun ξ => Sum.elim b (P.h ξ)
  -- gamma as a single LP value
  have hgam : ∀ ξ, gamma P ξ = sInf ((fun y : Fin n₁ ⊕ Fin n₂ → ℝ => ((d ⬝ᵥ y : ℝ) : EReal)) ''
      {y | 0 ≤ y ∧ Mb *ᵥ y = z ξ}) := by
    intro ξ
    unfold gamma
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hA, hTW, hx, hy⟩, rfl⟩
      refine ⟨Sum.elim x y, ⟨?_, ?_⟩, ?_⟩
      · rintro (k | k)
        · exact hx k
        · exact hy k
      · rw [fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, z]
        rw [show A *ᵥ x = b from hA, ← hTW, hT, hW]
      · simp only [d, sumElim_dotProduct_sumElim, hq]; rfl
    · rintro ⟨y, ⟨hy, hMy⟩, rfl⟩
      refine ⟨y ∘ Sum.inl, y ∘ Sum.inr, ⟨?_, ?_, fun k => hy _, fun k => hy _⟩, ?_⟩
      · have := congrFun hMy
        rw [fromBlocks_mulVec] at this
        funext i; exact (by simpa [z] using this (Sum.inl i) : (A *ᵥ (y ∘ Sum.inl)) i = b i)
      · have := congrFun hMy
        rw [fromBlocks_mulVec] at this
        funext i; simpa [z, hT, hW] using this (Sum.inr i)
      · rw [hq]
        conv_rhs => rw [← Sum.elim_comp_inl_inr y]
        simp only [d, sumElim_dotProduct_sumElim]
        rfl
  have hzi : ∀ i, Integrable (fun ξ => z ξ i) μ := by
    rintro (i | i)
    · exact integrable_const _
    · simpa [z, hh] using (KMS23_affine_integral μ hξ (h₀ i) (fun j => hc j i)).1
  have hzbar : (fun i => ∫ ξ, z ξ i ∂μ) = z (xiBar μ) := by
    funext i
    rcases i with i | i
    · simp [z]
    · simpa [z, hh] using (KMS23_affine_integral μ hξ (h₀ i) (fun j => hc j i)).2
  have hJ := lpValue_jensen Mb d μ z hzi
  rw [hzbar] at hJ
  have hfun : gamma P = fun ξ => sInf ((fun y : Fin n₁ ⊕ Fin n₂ → ℝ => ((d ⬝ᵥ y : ℝ) : EReal)) ''
      {y | 0 ≤ y ∧ Mb *ᵥ y = z ξ}) := funext hgam
  unfold EV WS
  rw [hfun]
  exact hJ
