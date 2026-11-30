-- Prove2me | solution 1 for Auto.integral_normSq_sum_bigU_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:28:37.26651+00:00
-- url     : https://prove2.me/submissions/b4c4b9c8-4983-4752-a6fd-579ae55a8dc6

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_1a.hex_ad.Thm_Auto_integrable_bigU_mul_conj_bigU
public import Theorems.hex_85.hex_d2.Thm_Auto_norm_integral_bigU_mul_conj_bigU_le
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open MeasureTheory
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution {M : ℕ} {μ : Measure α} {f : Fin M → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) (L : ℕ)
    (horth : ∀ s s' : ℕ, s + 4 ≤ s' → (∫ x, bigU f s x * conj (bigU f s' x) ∂μ) = 0) :
    (∫ x, ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 ∂μ)
      ≤ 7 * L * (2 * psiL1 * nrmS μ f ^ 2) ^ 2 := by
  have hBnn : (0:ℝ) ≤ (2 * psiL1 * nrmS μ f ^ 2) ^ 2 := sq_nonneg _
  -- the other order of the vanishing
  have hother : ∀ s s' : ℕ, s' + 4 ≤ s →
      (∫ x, bigU f s x * conj (bigU f s' x) ∂μ) = 0 := by
    intro s s' h
    have hcc : (∫ x, bigU f s x * conj (bigU f s' x) ∂μ)
        = conj (∫ x, bigU f s' x * conj (bigU f s x) ∂μ) := by
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only []
      rw [map_mul, Complex.conj_conj]
      ring
    rw [hcc, horth s' s h, map_zero]
  -- the pointwise expansion of the square
  have hx : ∀ x : α,
      (∑ s ∈ Finset.range L, ∑ s' ∈ Finset.range L, bigU f s x * conj (bigU f s' x))
        = ((‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hAc : (((∫ x, ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 ∂μ : ℝ)) : ℂ)
      = ∑ s ∈ Finset.range L, ∑ s' ∈ Finset.range L,
          ∫ x, bigU f s x * conj (bigU f s' x) ∂μ := by
    rw [← integral_complex_ofReal,
      integral_congr_ae (ae_of_all _ fun x ↦ (hx x).symm),
      integral_finsetSum _ (fun s _ ↦ integrable_finsetSum _ fun s' _ ↦
        integrable_bigU_mul_conj_bigU hf.memLp s s')]
    exact Finset.sum_congr rfl fun s _ ↦
      integral_finsetSum _ fun s' _ ↦ integrable_bigU_mul_conj_bigU hf.memLp s s'
  -- the row bound: at most seven nonzero pairings
  have hrow : ∀ s ∈ Finset.range L,
      (∑ s' ∈ Finset.range L, ‖∫ x, bigU f s x * conj (bigU f s' x) ∂μ‖)
        ≤ 7 * (2 * psiL1 * nrmS μ f ^ 2) ^ 2 := by
    intro s _
    set T : Finset ℕ :=
      (Finset.range L).filter (fun t ↦ s < t + 4 ∧ t < s + 4) with hT
    have hvanish : ∀ t ∈ Finset.range L, t ∉ T →
        ‖∫ x, bigU f s x * conj (bigU f t x) ∂μ‖ = 0 := by
      intro t ht hnt
      rw [hT, Finset.mem_filter] at hnt
      have hcase : s + 4 ≤ t ∨ t + 4 ≤ s := by
        by_contra hcon
        exact hnt ⟨ht, by omega, by omega⟩
      rcases hcase with h | h
      · rw [horth s t h, norm_zero]
      · rw [hother s t h, norm_zero]
    have hsplit : (∑ t ∈ T, ‖∫ x, bigU f s x * conj (bigU f t x) ∂μ‖)
        = ∑ t ∈ Finset.range L, ‖∫ x, bigU f s x * conj (bigU f t x) ∂μ‖ :=
      Finset.sum_subset (by rw [hT]; exact Finset.filter_subset _ _) hvanish
    have hcard : T.card ≤ 7 := by
      have hsub : T ⊆ Finset.Icc (s - 3) (s + 3) := by
        intro t ht
        rw [hT, Finset.mem_filter] at ht
        rw [Finset.mem_Icc]
        omega
      calc T.card ≤ (Finset.Icc (s - 3) (s + 3)).card := Finset.card_le_card hsub
        _ = s + 3 + 1 - (s - 3) := Nat.card_Icc _ _
        _ ≤ 7 := by omega
    rw [← hsplit]
    have hle : (∑ t ∈ T, ‖∫ x, bigU f s x * conj (bigU f t x) ∂μ‖)
        ≤ T.card • (2 * psiL1 * nrmS μ f ^ 2) ^ 2 :=
      Finset.sum_le_card_nsmul _ _ _ fun t _ ↦
        norm_integral_bigU_mul_conj_bigU_le hf h29 s t
    rw [nsmul_eq_mul] at hle
    refine hle.trans ?_
    have hc : (T.card : ℝ) ≤ 7 := by exact_mod_cast hcard
    nlinarith
  -- assemble
  have hAnn : (0:ℝ) ≤ ∫ x, ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 ∂μ :=
    integral_nonneg fun x ↦ by positivity
  have hnorm : ‖(((∫ x, ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 ∂μ : ℝ)) : ℂ)‖
      = ∫ x, ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 ∂μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hAnn]
  calc (∫ x, ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 ∂μ)
      = ‖(((∫ x, ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 ∂μ : ℝ)) : ℂ)‖ := hnorm.symm
    _ = ‖∑ s ∈ Finset.range L, ∑ s' ∈ Finset.range L,
          ∫ x, bigU f s x * conj (bigU f s' x) ∂μ‖ := by rw [hAc]
    _ ≤ ∑ s ∈ Finset.range L, ‖∑ s' ∈ Finset.range L,
          ∫ x, bigU f s x * conj (bigU f s' x) ∂μ‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ Finset.range L, ∑ s' ∈ Finset.range L,
          ‖∫ x, bigU f s x * conj (bigU f s' x) ∂μ‖ :=
        Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.range L, 7 * (2 * psiL1 * nrmS μ f ^ 2) ^ 2 :=
        Finset.sum_le_sum hrow
    _ = 7 * L * (2 * psiL1 * nrmS μ f ^ 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
end Auto
