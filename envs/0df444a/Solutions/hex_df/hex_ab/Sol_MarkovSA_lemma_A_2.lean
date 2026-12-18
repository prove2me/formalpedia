-- Prove2me | solution 1 for MarkovSA.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T06:04:02.073493+00:00
-- url     : https://prove2.me/submissions/d838ba4f-70da-4faa-882f-b5efc4ff5442

import Mathlib
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Definitions.hex_19.hex_3f.Def_MarkovSA_Fbar
import Definitions.hex_e2.hex_14.Def_MarkovSA_saIter
import Definitions.hex_d0.hex_36.Def_MarkovSA_sigmaF
import Definitions.hex_bc.hex_f9.Def_MarkovSA_IsMarkovWrt
import Definitions.hex_54.hex_d1.Def_MarkovSA_Assumption21
import Definitions.hex_e2.hex_95.Def_MarkovSA_Assumption22
import Definitions.hex_21.hex_7c.Def_MarkovSA_Assumption23
import Definitions.hex_a3.hex_d2.Def_MarkovSA_Assumption24
import Definitions.hex_b9.hex_07.Def_MarkovSA_IsSAInstance
import Definitions.hex_a8.hex_7b.Def_MarkovSA_IsNormFun
import Definitions.hex_55.hex_27.Def_MarkovSA_IsSmoothNorm
import Definitions.hex_21.hex_fb.Def_MarkovSA_IsSmoothingData
import Definitions.hex_3f.hex_b2.Def_MarkovSA_phi1
import Definitions.hex_7a.hex_de.Def_MarkovSA_phi2
import Definitions.hex_ff.hex_78.Def_MarkovSA_phi3
import Definitions.hex_b6.hex_06.Def_MarkovSA_Aconst
import Definitions.hex_31.hex_e2.Def_MarkovSA_Bconst
import Definitions.hex_32.hex_cb.Def_MarkovSA_c1
import Definitions.hex_f8.hex_b5.Def_MarkovSA_c2
import Definitions.hex_8b.hex_30.Def_MarkovSA_stepMix
import Definitions.hex_19.hex_0d.Def_MarkovSA_winSum
import Definitions.hex_d0.hex_c7.Def_MarkovSA_Kidx
import Definitions.hex_5d.hex_b1.Def_MarkovSA_ConditionA1
import Definitions.hex_8a.hex_c5.Def_MarkovSA_polyStep
import Definitions.hex_2f.hex_77.Def_MarkovSA_Admissible
import Definitions.hex_86.hex_66.Def_MarkovSA_moreauM
open MeasureTheory

namespace Bridge
open MeasureTheory MarkovSA Finset
lemma pathwise_window_drift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*}
    (F : E → 𝒴 → E) (x₀ : E) (Y : ℕ → Ω → 𝒴) (w : ℕ → Ω → E)
    (α : ℕ → ℝ) (A₁ B₁ A₂ B₂ : ℝ)
    (hF : Assumption21 F A₁ B₁) (hA₂ : 0 < A₂) (hB₂ : 0 < B₂)
    (hα : ∀ k, 0 ≤ α k) (ω : Ω)
    (hw : ∀ k, ‖w k ω‖ ≤ A₂ * ‖saIter F α x₀ Y w k ω‖ + B₂)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hwin : winSum α k₁ k₂ ≤ 1 / (4 * Aconst A₁ A₂)) :
    ∀ k ∈ Finset.Icc k₁ k₂,
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        2 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂) ∧
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        4 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₂ ω‖ + Bconst B₁ B₂) := by
  let x := fun m => saIter F α x₀ Y w m ω
  let A := Aconst A₁ A₂
  let B := Bconst B₁ B₂
  have hA₁ : 0 < A₁ := hF.1
  have hB₁ : 0 < B₁ := hF.2.1
  have hA : 0 < A := by dsimp [A, Aconst]; linarith
  have hB : 0 < B := by dsimp [B, Bconst]; linarith
  have hF_norm : ∀ z y, ‖F z y‖ ≤ A₁ * ‖z‖ + B₁ := fun z y => by
    have h1 := norm_add_le (F z y - F 0 y) (F 0 y)
    rw [sub_add_cancel] at h1
    have h2 := hF.2.2.1 z 0 y
    rw [sub_zero] at h2
    linarith [hF.2.2.2 y]
  have hstep : ∀ j, ‖x (j + 1) - x j‖ ≤ α j * (A * ‖x j‖ + B) := fun j => by
    dsimp only [x]
    simp only [saIter, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hα j)]
    refine mul_le_mul_of_nonneg_left ?_ (hα j)
    have h1 := norm_add_le (F (x j) (Y j ω) - x j) (w j ω)
    have h2 := norm_sub_le (F (x j) (Y j ω)) (x j)
    dsimp [A, B, Aconst, Bconst]
    rw [add_mul, add_mul, one_mul]
    linarith [hF_norm (x j) (Y j ω), hw j]
  have hwin_le : ∀ m, k₁ ≤ m → m ≤ k₂ →
      ‖x m‖ ≤ (1 + 2 * A * winSum α k₁ m) * ‖x k₁‖ + 2 * B * winSum α k₁ m := by
    have hX₀ : 0 ≤ ‖x k₁‖ + B / A := add_nonneg (norm_nonneg _) (div_nonneg hB.le hA.le)
    suffices h : ∀ m, k₁ ≤ m → m ≤ k₂ →
        ‖x m‖ + B / A ≤ (1 + 2 * A * winSum α k₁ m) * (‖x k₁‖ + B / A) by
      intro m hm₁ hm₂
      have heq : (1 + 2 * A * winSum α k₁ m) * (‖x k₁‖ + B / A) - B / A =
          (1 + 2 * A * winSum α k₁ m) * ‖x k₁‖ + 2 * B * winSum α k₁ m := by
        field_simp [hA.ne']; ring
      linarith [h m hm₁ hm₂]
    intro m hm₁ hm₂
    induction m, hm₁ using Nat.le_induction with
    | base => simp [winSum]
    | succ j hj₁ ih =>
      have hj_lt := Nat.lt_of_succ_le hm₂
      have hrec : ‖x (j + 1)‖ + B / A ≤ (1 + A * α j) * (‖x j‖ + B / A) := by
        have htri := norm_add_le (x j) (x (j + 1) - x j)
        rw [add_sub_cancel] at htri
        rw [show (1 + A * α j) * (‖x j‖ + B / A) =
            ‖x j‖ + α j * (A * ‖x j‖ + B) + B / A by field_simp [hA.ne']; ring]
        linarith [hstep j]
      have hsum_j : winSum α k₁ j ≤ winSum α k₁ k₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hj_lt.le)
          (fun _ _ _ => hα _)
      have h2AS : 2 * A * winSum α k₁ j ≤ 1 := by
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp (hsum_j.trans hwin)]
      have hprod : (1 + A * α j) * (1 + 2 * A * winSum α k₁ j) ≤
          1 + 2 * A * winSum α k₁ (j + 1) := by
        dsimp only [winSum] at h2AS ⊢
        rw [Finset.sum_Ico_succ_top hj₁]
        nlinarith [mul_nonneg hA.le (hα j)]
      have h1a : 0 ≤ 1 + A * α j := by linarith [mul_nonneg hA.le (hα j)]
      exact hrec.trans ((mul_le_mul_of_nonneg_left (ih hj_lt.le) h1a).trans
        ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hprod hX₀)))
  have htwo : ∀ k, k₁ ≤ k → k ≤ k₂ →
      ‖x k - x k₁‖ ≤ 2 * winSum α k₁ k₂ * (A * ‖x k₁‖ + B) := by
    intro k hk₁ hk₂
    have hM₀ : 0 ≤ A * ‖x k₁‖ + B := add_nonneg (mul_nonneg hA.le (norm_nonneg _)) hB.le
    suffices h : ∀ m, k₁ ≤ m → m ≤ k₂ →
        ‖x m - x k₁‖ ≤ 2 * winSum α k₁ m * (A * ‖x k₁‖ + B) by
      refine (h k hk₁ hk₂).trans ?_
      gcongr
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hk₂)
        (fun _ _ _ => hα _)
    intro m hm₁ hm₂
    induction m, hm₁ using Nat.le_induction with
    | base => simp [winSum]
    | succ j hj₁ ih =>
      have hj_lt := Nat.lt_of_succ_le hm₂
      have hxj := hwin_le j hj₁ hj_lt.le
      have hsum_j : winSum α k₁ j ≤ winSum α k₁ k₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hj_lt.le)
          (fun _ _ _ => hα _)
      have h2AS : 2 * A * winSum α k₁ j ≤ 1 := by
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp (hsum_j.trans hwin)]
      have hAB_j : A * ‖x j‖ + B ≤ 2 * (A * ‖x k₁‖ + B) := by
        have hsum_nn : 0 ≤ winSum α k₁ j := Finset.sum_nonneg fun _ _ => hα _
        have h4AB : 4 * winSum α k₁ j * B ≤ B / A := by
          rw [le_div_iff₀ hA]
          nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp (hsum_j.trans hwin)]
        have h1 : A * ‖x j‖ ≤ A * ((1 + 2 * A * winSum α k₁ j) * ‖x k₁‖ + 2 * B * winSum α k₁ j) :=
          mul_le_mul_of_nonneg_left hxj hA.le
        have h2 : A * ((1 + 2 * A * winSum α k₁ j) * ‖x k₁‖ + 2 * B * winSum α k₁ j) =
            (1 + 2 * A * winSum α k₁ j) * (A * ‖x k₁‖) + 2 * A * winSum α k₁ j * B := by ring
        have h3 : (1 + 2 * A * winSum α k₁ j) * (A * ‖x k₁‖) ≤ 2 * (A * ‖x k₁‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hA.le (norm_nonneg _))
        have h4 : 2 * A * winSum α k₁ j * B ≤ B := by nlinarith
        linarith
      have htri := norm_add_le (x j - x k₁) (x (j + 1) - x j)
      rw [show (x j - x k₁) + (x (j + 1) - x j) = x (j + 1) - x k₁ by abel] at htri
      have hsj := (hstep j).trans (mul_le_mul_of_nonneg_left hAB_j (hα j))
      rw [winSum, Finset.sum_Ico_succ_top hj₁]
      change ‖x (j + 1) - x k₁‖ ≤ 2 * (winSum α k₁ j + α j) * (A * ‖x k₁‖ + B)
      linarith [ih hj_lt.le]
  have h1k2 := htwo k₂ hk₁₂ le_rfl
  have h4A : 2 * A * winSum α k₁ k₂ ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp hwin]
  have hxk1 : A * ‖x k₁‖ + B ≤ 2 * (A * ‖x k₂‖ + B) := by
    have htr : ‖x k₁‖ ≤ ‖x k₂ - x k₁‖ + ‖x k₂‖ := by
      have h0 := norm_add_le (x k₁ - x k₂) (x k₂)
      rw [sub_add_cancel, norm_sub_rev] at h0
      exact h0
    have hAx : A * ‖x k₁‖ ≤ (1 / 2) * (A * ‖x k₁‖ + B) + A * ‖x k₂‖ := by
      have hAm : A * ‖x k₂ - x k₁‖ ≤ 2 * A * winSum α k₁ k₂ * (A * ‖x k₁‖ + B) := by
        linarith [mul_le_mul_of_nonneg_left h1k2 hA.le]
      have hM₀ : 0 ≤ A * ‖x k₁‖ + B := add_nonneg (mul_nonneg hA.le (norm_nonneg _)) hB.le
      nlinarith [mul_le_mul_of_nonneg_left htr hA.le, mul_le_mul_of_nonneg_right h4A hM₀]
    linarith
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk2 := htwo k hk.1 hk.2
  refine ⟨hk2, hk2.trans ?_⟩
  have hwin_nn : 0 ≤ winSum α k₁ k₂ := Finset.sum_nonneg fun _ _ => hα _
  nlinarith

theorem lemma_A_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω)
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (hwin : winSum α k₁ k₂ ≤ 1 / (4 * Aconst A₁ A₂)) :
    ∀ᵐ ω ∂Pr, ∀ k ∈ Finset.Icc k₁ k₂,
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        2 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂) ∧
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        4 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₂ ω‖ + Bconst B₁ B₂) := by
  have hae : ∀ᵐ ω ∂Pr, ∀ k, ‖w k ω‖ ≤ A₂ * ‖saIter F α x₀ Y w k ω‖ + B₂ :=
    ae_all_iff.mpr hinst.2.2.2.2.2.2.2.2.2
  filter_upwards [hae] with ω hω
  exact pathwise_window_drift F x₀ Y w α A₁ B₁ A₂ B₂ hinst.1 hinst.2.2.2.2.2.1
    hinst.2.2.2.2.2.2.1 (fun j => (hpos j).le) ω hω hk hwin

theorem corollary_A_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω)
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (hwin : winSum α k₁ k₂ ≤ 1 / (4 * Aconst A₁ A₂)) :
    ∀ᵐ ω ∂Pr, ∀ k ∈ Finset.Icc k₁ k₂,
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        max ‖saIter F α x₀ Y w k₁ ω‖ ‖saIter F α x₀ Y w k₂ ω‖ + Bconst B₁ B₂ / Aconst A₁ A₂ := by
  have hA₁ : 0 < A₁ := hinst.1.1
  have hA₂ : 0 < A₂ := hinst.2.2.2.2.2.1
  have hA : 0 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  have hB₁ : 0 < B₁ := hinst.1.2.1
  have hB₂ : 0 < B₂ := hinst.2.2.2.2.2.2.1
  have hB : 0 ≤ Bconst B₁ B₂ := by dsimp [Bconst]; linarith
  filter_upwards [lemma_A_2 Pr P μ β A₁ B₁ A₂ B₂ α hpos F x₀ xstar Y G w hinst k₁ k₂ hk hwin]
    with ω hω k hk_mem
  have h2 := (hω k hk_mem).1
  have hle1 : 2 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂) ≤
      ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂ / Aconst A₁ A₂ := by
    have h4 : 4 * Aconst A₁ A₂ * winSum α k₁ k₂ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Aconst A₁ A₂)).mp hwin
    have hw_nn : 0 ≤ winSum α k₁ k₂ := Finset.sum_nonneg fun _ _ => (hpos _).le
    have h1a : 2 * winSum α k₁ k₂ * Aconst A₁ A₂ ≤ 1 := by linarith
    have h2b : 2 * winSum α k₁ k₂ * Bconst B₁ B₂ ≤ Bconst B₁ B₂ / Aconst A₁ A₂ := by
      rw [le_div_iff₀ hA]
      nlinarith
    nlinarith [norm_nonneg (saIter F α x₀ Y w k₁ ω)]
  exact h2.trans (hle1.trans (by gcongr; exact le_max_left _ _))

end Bridge

section
open MarkovSA

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (_hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (_hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (_hA1 : ConditionA1 (stepMix P μ α) α (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂))
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (hwin : winSum α k₁ k₂ ≤ 1 / (4 * Aconst A₁ A₂)) :
    ∀ᵐ ω ∂Pr, ∀ k ∈ Finset.Icc k₁ k₂,
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤ 2 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂) ∧
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤ 4 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₂ ω‖ + Bconst B₁ B₂) :=
  Bridge.lemma_A_2 Pr P μ β A₁ B₁ A₂ B₂ α hpos F x₀ xstar Y G w hinst k₁ k₂ hk hwin

end
