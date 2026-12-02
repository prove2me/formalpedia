-- Prove2me | solution 1 for MLLangevin.General.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:58:14.267313+00:00
-- url     : https://prove2.me/submissions/52b32bfd-5fb4-48c0-901a-2534603fd12b

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting
import Theorems.hex_5a.hex_21.Thm_MLLangevin_General_bias_estimator_le
import Theorems.hex_31.hex_5b.Thm_MLLangevin_General_variance_estimator_le
import Theorems.hex_04.hex_2e.Thm_MLLangevin_General_display_28


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

lemma lipConst_spec {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) :
    0 ≤ lipConst f ∧ ∀ x y, |f x - f y| ≤ lipConst f * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := hf
  have hne : ({K : ℝ | 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖} : Set ℝ).Nonempty := by
    refine ⟨K, K.2, fun x y => ?_⟩
    have := hK.dist_le_mul x y
    simpa [Real.dist_eq, dist_eq_norm] using this
  have hbdd : BddBelow ({K : ℝ | 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖} : Set ℝ) :=
    ⟨0, fun K hK => hK.1⟩
  refine ⟨le_csInf hne (fun K hK => hK.1), fun x y => ?_⟩
  by_cases hxy : x = y
  · simp [hxy]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : |f x - f y| / ‖x - y‖ ≤ lipConst f := by
    apply le_csInf hne
    intro K hK
    rw [div_le_iff₀ hpos]
    exact hK.2 x y
  rwa [div_le_iff₀ hpos] at this

lemma lipConst_nonneg {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) : 0 ≤ lipConst f :=
  (lipConst_spec hf).1

lemma abs_sub_le_lipConst {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) (x y : Rd d) :
    |f x - f y| ≤ lipConst f * ‖x - y‖ := (lipConst_spec hf).2 x y

lemma lipConst_continuous {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) : Continuous f := by
  obtain ⟨K, hK⟩ := hf; exact hK.continuous

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma integral_sq_eq_lpNorm_sq {u : Ω → ℝ} (hu : MemLp u 2 P) :
    ∫ ω, u ω ^ 2 ∂P = lpNorm u 2 P ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hu.1]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  have hnn : 0 ≤ ∫ ω, |u ω| ^ (2 : ℝ) ∂P := integral_nonneg (fun _ => by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma abs_integral_mul_le_lpNorm {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    |∫ ω, u ω * v ω ∂P| ≤ lpNorm u 2 P * lpNorm v 2 P := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := integral_mul_norm_le_Lp_mul_Lq hpq (by simpa using hu) (by simpa using hv)
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hu.1,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hv.1]
  simp only [ENNReal.toReal_ofNat]
  have e : ∀ w : Ω → ℝ, (∫ a, ‖w a‖ ^ (2:ℝ) ∂P) ^ (1 / (2:ℝ)) = (∫ a, ‖w a‖ ^ (2:ℝ) ∂P) ^ (1 / (2:ℝ)) :=
    fun _ => rfl
  refine le_trans ?_ (h.trans (le_of_eq ?_))
  swap
  · norm_num
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  congr 1; funext ω; simp [abs_mul]

lemma lpNorm_nonneg' (u : Ω → ℝ) : 0 ≤ lpNorm u 2 P := lpNorm_nonneg

/-- variance is at most the second moment around any constant -/
lemma variance_le_lpNorm_sub_sq [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) (c : ℝ) :
    variance A P ≤ lpNorm (fun ω => A ω - c) 2 P ^ 2 := by
  have h1 : variance A P = variance (fun ω => A ω - c) P :=
    (variance_sub_const hA.1 c).symm
  rw [h1]
  have hm : MemLp (fun ω => A ω - c) 2 P := hA.sub (memLp_const c)
  refine (variance_le_expectation_sq hm.1).trans (le_of_eq ?_)
  rw [← integral_sq_eq_lpNorm_sq hm]
  rfl

lemma lpNorm_sub_integral_sq [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) :
    lpNorm (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P ^ 2 = variance A P := by
  have hm : MemLp (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P := hA.sub (memLp_const _)
  rw [variance_eq_integral hA.1.aemeasurable, ← integral_sq_eq_lpNorm_sq hm]

lemma lpNorm_sub_integral_le [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) (c : ℝ) :
    lpNorm (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P ≤ lpNorm (fun ω => A ω - c) 2 P := by
  have h := variance_le_lpNorm_sub_sq hA c
  rw [← lpNorm_sub_integral_sq hA] at h
  exact (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp h

/-- covariance as a centred product -/
lemma covariance_eq_integral_centered_mul [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    cov[A, B; P] = ∫ ω, (A ω - ∫ ω', A ω' ∂P) * B ω ∂P := by
  rw [covariance]
  have hAc : MemLp (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P := hA.sub (memLp_const _)
  have hi1 : Integrable (fun ω => (A ω - ∫ ω', A ω' ∂P) * B ω) P := hAc.integrable_mul hB
  have hi2 : Integrable (fun ω => (A ω - ∫ ω', A ω' ∂P) * (∫ ω', B ω' ∂P)) P :=
    (hAc.integrable one_le_two).mul_const _
  have : ∀ ω, (A ω - ∫ ω', A ω' ∂P) * (B ω - ∫ ω', B ω' ∂P)
      = (A ω - ∫ ω', A ω' ∂P) * B ω - (A ω - ∫ ω', A ω' ∂P) * (∫ ω', B ω' ∂P) := fun ω => by ring
  simp_rw [this]
  rw [integral_sub hi1 hi2, integral_mul_const, integral_sub (hA.integrable one_le_two)
    (integrable_const _)]
  simp

/-- Cauchy–Schwarz for covariance -/
lemma abs_covariance_le [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P)
    (hB : MemLp B 2 P) (cA cB : ℝ) :
    |cov[A, B; P]| ≤ lpNorm (fun ω => A ω - cA) 2 P * lpNorm (fun ω => B ω - cB) 2 P := by
  rw [covariance]
  refine (abs_integral_mul_le_lpNorm (hA.sub (memLp_const _)) (hB.sub (memLp_const _))).trans ?_
  exact mul_le_mul (lpNorm_sub_integral_le hA cA) (lpNorm_sub_integral_le hB cB) lpNorm_nonneg
    lpNorm_nonneg

end L2

end MLLangevin.General


open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution :
    ∃ cu : ℝ, ∀ {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → ℝ≥0 → Ω → Rd d), (∀ r, EthierKurtz.IsStandardBrownian P (B r)) →
      iIndepFun (fun r ω => fun t => B r t ω) P →
      ∀ (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)),
      (∃ K, LipschitzWith K b) → (∃ K, LipschitzWith K σ) →
      ∀ (f : Rd d → ℝ), (∃ K, LipschitzWith K f) →
      ∀ (π : Measure (Rd d)) [IsProbabilityMeasure π] (πγ : ℝ → Measure (Rd d))
        (α 𝔞 δ η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₃ c₄ : ℝ),
      (∀ γ ∈ Set.Ioc (0 : ℝ) η₀, IsProbabilityMeasure (πγ γ)) →
      Integrable f π → (∀ γ ∈ Set.Ioc (0 : ℝ) η₀, Integrable f (πγ γ)) →
      0 < α → 1 ≤ 𝔞 → 𝔞 ≤ 2 → 0 < η₀ → η₀ ≤ 1 / 2 →
      (∀ r, H1 P b σ (B r) f πγ α η₀ c₁) → (∀ r, H2 P b σ (B r) x₀ η₀ 𝔞 c₂) →
      H3 f π πγ η₀ 𝔞 δ c₃ → (∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄) →
      ∀ (γ₀ : ℝ) (R : ℕ) (τ T₀ : ℝ), 0 < γ₀ → γ₀ ≤ η₀ → α * γ₀ ≤ 1 → 1 ≤ R → 0 < T₀ →
      0 ≤ τ → τ ≤ geomHorizon T₀ 𝔞 R / 2 →
      eLpNorm (fun ω => estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f ω - ∫ y, f y ∂π) 2 P ^ 2
          ≤ ENNReal.ofReal (lipConst f ^ 2 *
              (cu / (α * T₀)
                  * (c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R)
                + (c₃ * levelStep γ₀ R ^ δ
                    + cu * c₁ x₀ / (α * T₀) * Real.exp (-α * τ)
                      * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ))) ^ 2)) ∧
        cost R γ₀ (geomHorizon T₀ 𝔞)
          ≤ if 1 < 𝔞 then T₀ / γ₀ * (1 + 3 / 2 * ((2 : ℝ) ^ ((𝔞 - 1) / 2) - 1)⁻¹)
            else T₀ * (1 + 3 / 2 * (R : ℝ)) / γ₀ := by
  refine ⟨10000, ?_⟩
  intro d Ω _ P _ B hB hind b σ hb hσ f hf π _ πγ α 𝔞 δ η₀ x₀ c₁ c₂ c₃ c₄ hπγ hfπ hfπγ hα h𝔞1
    h𝔞2 hη₀ hη₀2 hH1 hH2 hH3 hH4 γ₀ R τ T₀ hγ₀ hγη hαγ hR hT₀ hτ hτR
  refine ⟨?_, display_28 𝔞 γ₀ T₀ R ⟨h𝔞1, h𝔞2⟩ hγ₀ hT₀⟩
  obtain ⟨-, hbias⟩ := bias_estimator_le P B hB b σ hb hσ f hf π πγ α 𝔞 δ η₀ x₀ c₁ c₃ c₄ hα h𝔞1
    hH1 hH3 hH4 γ₀ ⟨hγ₀, hγη⟩ R τ T₀ hτ hT₀ (by linarith)
  obtain ⟨hmem, hvar⟩ := variance_estimator_le P B hB hind b σ hb hσ f hf πγ α 𝔞 η₀ x₀ c₁ c₂ c₄
    hα ⟨h𝔞1, h𝔞2⟩ hη₀2 hH1 hH2 hH4 γ₀ ⟨hγ₀, hγη⟩ hαγ R τ T₀ hτ hT₀ (by linarith)
  set Y := estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f with hY
  set c := ∫ y, f y ∂π with hc
  set L := lipConst f with hL
  set M := ∫ ω, Y ω ∂P with hM
  set S := c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R with hS
  set E := Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) with hE
  have hZ : MemLp (fun ω => Y ω - c) 2 P := hmem.sub (memLp_const c)
  -- second moment = variance + squared bias
  have hsq : ∫ ω, (Y ω - c) ^ 2 ∂P = variance Y P + (M - c) ^ 2 := by
    have h1 := variance_eq_sub hZ
    have h2 : variance (fun ω => Y ω - c) P = variance Y P := variance_sub_const hmem.1 c
    have h3 : ∫ ω, (Y ω - c) ∂P = M - c := by
      rw [integral_sub (hmem.integrable one_le_two) (integrable_const c), integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]; rfl
    rw [h2] at h1
    have h4 : P[(fun ω => Y ω - c) ^ 2] = ∫ ω, (Y ω - c) ^ 2 ∂P := rfl
    have h5 : P[fun ω => Y ω - c] = M - c := h3
    rw [h4, h5] at h1
    linarith
  rw [← ofReal_lpNorm hZ, ← ENNReal.ofReal_pow lpNorm_nonneg, ← integral_sq_eq_lpNorm_sq hZ, hsq]
  apply ENNReal.ofReal_le_ofReal
  -- bias part
  have hK0 : 0 ≤ c₁ x₀ * L := by
    have h0 := hH1 0 x₀ γ₀ ⟨hγ₀, hγη⟩ 0
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hαT : 0 < α * T₀ := mul_pos hα hT₀
  have hE0 : 0 ≤ E := by positivity
  set Wt := c₁ x₀ * L / (α * T₀) * E with hWt
  have hW0 : 0 ≤ Wt := by positivity
  have hexp : 8 * Real.exp (α * γ₀) ≤ 10000 := by
    have := Real.exp_le_exp.mpr hαγ
    have he := Real.exp_one_lt_d9
    linarith
  have hb' : |M - c| ≤ c₃ * L * levelStep γ₀ R ^ δ + 8 * Real.exp (α * γ₀) * Wt := by
    have e : 8 * Real.exp (α * γ₀) * c₁ x₀ * L / (α * T₀) * Real.exp (-α * τ)
        * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) = 8 * Real.exp (α * γ₀) * Wt := by
      rw [hWt, hE]; ring
    rw [← e]; exact hbias
  have hLX : |M - c| ≤ L * (c₃ * levelStep γ₀ R ^ δ + 10000 * c₁ x₀ / (α * T₀) * Real.exp (-α * τ)
      * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ))) := by
    have e : L * (c₃ * levelStep γ₀ R ^ δ + 10000 * c₁ x₀ / (α * T₀) * Real.exp (-α * τ)
        * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ))) = c₃ * L * levelStep γ₀ R ^ δ + 10000 * Wt := by
      rw [hWt, hE]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hexp hW0
    linarith
  have hsqb : (M - c) ^ 2 ≤ L ^ 2 * (c₃ * levelStep γ₀ R ^ δ + 10000 * c₁ x₀ / (α * T₀)
      * Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ))) ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hLX 2
  have hv' : variance Y P ≤ L ^ 2 * (10000 / (α * T₀) * S) := by
    have e : 10000 * L ^ 2 / (α * T₀) * S = L ^ 2 * (10000 / (α * T₀) * S) := by ring
    rw [← e]; exact hvar
  nlinarith
