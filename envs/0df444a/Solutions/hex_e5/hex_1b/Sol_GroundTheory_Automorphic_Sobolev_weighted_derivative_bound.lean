-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.weighted_derivative_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:59:55.343285+00:00
-- url     : https://prove2.me/submissions/1276e4d3-3c5f-4835-946d-7f4e10e1806b

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_b8.hex_3b.Thm_GroundTheory_Automorphic_Sobolev_wN_nonneg
import Theorems.hex_62.hex_68.Thm_GroundTheory_Automorphic_Sobolev_wN_step
import Theorems.hex_b9.hex_75.Thm_GroundTheory_Automorphic_Sobolev_sum_choose_weight_le
import Theorems.hex_8e.hex_9e.Thm_GroundTheory_Automorphic_Sobolev_sum_coef_weight_le
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α))
    {A₀ : ℝ} (hA₀0 : 0 ≤ A₀) (hA₀ : ∀ α ∈ A, ∀ x, ‖a α x‖ ≤ A₀) (hA : ∀ α ∈ A, mabs α ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u) (hu_c : HasCompactSupport u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχU : tsupport χ ⊆ U)
    {Ca Ma : ℝ} (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hcoef : ∀ α ∈ A, ∀ x ∈ U, ∀ i, hsD i (a α) x ≤ Ca * Ma ^ i * i.factorial)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hE : ∀ v : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ U → l2n (hsD m v) ≤
        C₀ * (l2n (fun x ↦ ‖diffOp A a v x‖) + ∑ j ∈ range m, l2n (hsD j v)))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ m → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i)) :
    ∃ B L : ℝ, 0 ≤ B ∧ 1 ≤ L ∧ ∀ p : ℕ, wN χ u p ≤ B * L ^ p * (p : ℝ) ^ p := by
  classical
  set B : ℝ := ∑ q ∈ range m, wN χ u q with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun q _ ↦ wN_nonneg _ _ _
  set Q : ℝ := C₀ * ((A.card : ℝ) * (2 * Ca * Ma) + (A.card : ℝ) * (A₀ * (2 ^ m * K)) +
    (m : ℝ) * (2 ^ m * K)) + 2 ^ m * K with hQ
  set L : ℝ := max (max 1 (2 * Ma)) Q with hL
  have hL1 : 1 ≤ L := le_max_of_le_left (le_max_left _ _)
  have hML : 2 * Ma ≤ L := le_max_of_le_left (le_max_right _ _)
  have hQL : Q ≤ L := le_max_right _ _
  refine ⟨B, L, hB0, hL1, fun p ↦ ?_⟩
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  rcases lt_or_ge p m with hpm | hpm
  · have h1 : wN χ u p ≤ B :=
      Finset.single_le_sum (fun q _ ↦ wN_nonneg χ u q) (Finset.mem_range.2 hpm)
    have h2 : 1 ≤ L ^ p * (p : ℝ) ^ p := by
      refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) ?_
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · exact one_le_pow₀ (by exact_mod_cast hp)
    calc wN χ u p ≤ B := h1
      _ ≤ B * (L ^ p * (p : ℝ) ^ p) := le_mul_of_one_le_right hB0 h2
      _ = B * L ^ p * (p : ℝ) ^ p := by ring
  · obtain ⟨k, rfl⟩ : ∃ k, p = m + k := ⟨p - m, by omega⟩
    set P := m + k with hP
    have hP1 : 1 ≤ P := by omega
    set T := B * L ^ (P - 1) * (P : ℝ) ^ P with hT
    have hT0 : 0 ≤ T := by
      have : (0 : ℝ) ≤ L := by linarith
      positivity
    have ih' : ∀ q, q < P → wN χ u q ≤ B * L ^ q * (q : ℝ) ^ q := fun q hq ↦ ih q hq
    have hstep := wN_step hm ha hA₀0 hA₀ hA hu hu_c hU hPu hχ h01 hχU hCa hMa hcoef hC₀ hE hK0
      hK k
    have hS1 : (∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * wN χ u (mabs α + ij.2)) ≤
        (A.card : ℝ) * (2 * Ca * Ma * T) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun α hα ↦ ?_
      refine sum_coef_weight_le hP1 (by have := hA α hα; omega) hCa hMa hB0 hL1 hML _
        fun ij hij ↦ ih' _ ?_
      have h1 : ij.1 + ij.2 = k := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
      have h2 := (Finset.mem_filter.1 hij).2
      have := hA α hα
      omega
    have hS2 : (∑ α ∈ A, A₀ * ∑ ij ∈ (antidiagonal (mabs α)).filter (fun ij ↦ 0 < ij.1),
        ((mabs α).choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) ≤
        (A.card : ℝ) * (A₀ * (2 ^ m * K * T)) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun α hα ↦ ?_
      have hαm := hA α hα
      refine mul_le_mul_of_nonneg_left ?_ hA₀0
      refine (sum_choose_weight_le (Finset.filter_subset _ _) hK0 hB0 hL1 hP1 _
        (fun ij hij ↦ ih' _ ?_) fun ij hij ↦ ?_).trans ?_
      · have h1 : ij.1 + ij.2 = mabs α := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
        have h2 := (Finset.mem_filter.1 hij).2
        omega
      · have h1 : ij.1 + ij.2 = mabs α := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
        have h2 := (Finset.mem_filter.1 hij).2
        constructor <;> omega
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hαm) hK0) hT0
    have hS3 : (∑ j ∈ range m, ∑ ij ∈ antidiagonal j,
        (j.choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) ≤
        (m : ℝ) * (2 ^ m * K * T) := by
      have := Finset.sum_le_card_nsmul (range m) (fun j ↦ ∑ ij ∈ antidiagonal j,
        (j.choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k))
        (2 ^ m * K * T) fun j hj ↦ by
          have hjm := Finset.mem_range.1 hj
          refine (sum_choose_weight_le (subset_refl _) hK0 hB0 hL1 hP1 _
            (fun ij hij ↦ ih' _ ?_) fun ij hij ↦ ?_).trans ?_
          · have h1 : ij.1 + ij.2 = j := mem_antidiagonal.1 hij
            omega
          · have h1 : ij.1 + ij.2 = j := mem_antidiagonal.1 hij
            constructor <;> omega
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hjm.le) hK0) hT0
      simpa [nsmul_eq_mul] using this
    have hS4 : (∑ ij ∈ (antidiagonal m).filter (fun ij ↦ 0 < ij.1),
        (m.choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) ≤
        2 ^ m * K * T := by
      refine sum_choose_weight_le (Finset.filter_subset _ _) hK0 hB0 hL1 hP1 _
        (fun ij hij ↦ ih' _ ?_) fun ij hij ↦ ?_
      · have h1 : ij.1 + ij.2 = m := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
        have h2 := (Finset.mem_filter.1 hij).2
        omega
      · have h1 : ij.1 + ij.2 = m := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
        have h2 := (Finset.mem_filter.1 hij).2
        constructor <;> omega
    calc wN χ u P ≤ _ := hstep
      _ ≤ C₀ * ((A.card : ℝ) * (2 * Ca * Ma * T) + (A.card : ℝ) * (A₀ * (2 ^ m * K * T)) +
            (m : ℝ) * (2 ^ m * K * T)) + 2 ^ m * K * T := by
          gcongr
      _ = Q * T := by simp only [hQ]; ring
      _ ≤ L * T := by gcongr
      _ = B * L ^ P * (P : ℝ) ^ P := by
          have hLP : L ^ P = L * L ^ (P - 1) := by rw [← pow_succ', Nat.sub_add_cancel hP1]
          rw [hLP, hT]; ring
end GroundTheory.Automorphic.Sobolev
