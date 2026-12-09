-- Prove2me | solution 1 for Noba2021.Bridges.finiteNegativeJumpTimeLaplaceLaw
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T22:38:52.627243+00:00
-- url     : https://prove2.me/submissions/d56eb5a7-192f-45ff-a47f-2b81fa3a89b6

import Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
import Theorems.hex_11.hex_9a.Thm_Noba2021_Bridges_compoundPoissonSeriesExponentialMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [IsFiniteMeasure ν] (hneg : ν (Ioi 0)=0) (t : ℝ≥0) :
    ∃ J : Measure ℝ, IsProbabilityMeasure J ∧
      (∀ ξ : ℝ, charFun J ξ =
        Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂ν))) ∧
      (∀ θ≥(0:ℝ), (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂J) =
        ENNReal.ofReal (Real.exp ((t:ℝ)*(∫ z, Real.exp (θ*z)-1 ∂ν)))) := by
  -- ν-a.e. z ≤ 0
  have hae0 : ∀ᵐ z ∂ν, z ≤ 0 := by
    rw [ae_iff]
    have hset : {z : ℝ | ¬z ≤ 0} = Ioi 0 := by
      ext z
      simp [not_le]
    rw [hset]
    exact hneg
  by_cases hlam0 : ν univ = 0
  · -- zero-rate case: J = dirac 0, ν = 0
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hlam0
    refine ⟨Measure.dirac 0, inferInstance, ?_, ?_⟩
    · intro ξ
      rw [charFun_apply_real]
      simp [hν0]
    · intro θ _
      have hmeas : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (θ * z))) := by
        fun_prop
      rw [lintegral_dirac' _ hmeas]
      simp [hν0]
  · -- positive finite total mass: normalized jump law μ and rate r = t * ν(univ)
    have hlamtop : ν univ ≠ ⊤ := measure_ne_top ν univ
    have hlampos : (0 : ℝ) < (ν univ).toReal := ENNReal.toReal_pos hlam0 hlamtop
    have hlamne : (ν univ).toReal ≠ 0 := ne_of_gt hlampos
    set μ : Measure ℝ := (ν univ)⁻¹ • ν with hμdef
    haveI : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      rw [hμdef, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hlam0 hlamtop]
    set r : ℝ≥0 := t * (ν univ).toNNReal with hrdef
    have hrreal : (r : ℝ) = (t : ℝ) * (ν univ).toReal := by
      simp [hrdef, ENNReal.toReal]
    -- the compound-Poisson law J (let-expanded form of the series)
    set W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m ∗ μ) n with hWdef
    set N : ℕ → Measure ℝ := fun n =>
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • W n with hNdef
    obtain ⟨hprob, hchar⟩ := Noba2021.Bridges.compoundPoissonProbabilitySeries μ r
    refine ⟨Measure.sum N, hprob, ?_, ?_⟩
    · -- characteristic function
      intro ξ
      have hsm : AEStronglyMeasurable
          (fun z : ℝ => Complex.exp ((↑(ξ * z) : ℂ) * Complex.I)) ν := by
        apply Continuous.aestronglyMeasurable
        fun_prop
      have hbound : ∀ z : ℝ, ‖Complex.exp ((↑(ξ * z) : ℂ) * Complex.I)‖ ≤ 1 := by
        intro z
        rw [Complex.norm_exp_ofReal_mul_I]
      have hint_exp : Integrable (fun z : ℝ => Complex.exp ((↑(ξ * z) : ℂ) * Complex.I)) ν :=
        Integrable.of_bound hsm 1 (Eventually.of_forall hbound)
      have hsm1 : AEStronglyMeasurable
          (fun z : ℝ => Complex.exp ((↑(ξ * z) : ℂ) * Complex.I) - 1) ν :=
        hsm.sub (aestronglyMeasurable_const)
      have hint1 : Integrable (fun z : ℝ => Complex.exp ((↑(ξ * z) : ℂ) * Complex.I) - 1) ν :=
        hint_exp.sub (integrable_const 1)
      have hcharμ : charFun μ ξ - 1 =
          ((ν univ).toReal)⁻¹ • (∫ z, Complex.exp ((↑(ξ * z) : ℂ) * Complex.I) - 1 ∂ν) := by
        have h1 : charFun μ ξ =
            ((ν univ).toReal)⁻¹ • (∫ z, Complex.exp ((↑(ξ * z) : ℂ) * Complex.I) ∂ν) := by
          rw [charFun_apply_real, hμdef, integral_smul_measure, ENNReal.toReal_inv]
          congr 1
          apply integral_congr_ae
          filter_upwards with z
          rw [Complex.ofReal_mul]
        have h2 : (∫ z, Complex.exp ((↑(ξ * z) : ℂ) * Complex.I) ∂ν) =
            (∫ z, Complex.exp ((↑(ξ * z) : ℂ) * Complex.I) - 1 ∂ν) + ((ν univ).toReal : ℂ) := by
          have hc1 : (∫ _z : ℝ, (1 : ℂ) ∂ν) = ((ν univ).toReal : ℂ) := by
            simp [integral_const, measureReal_def]
          rw [integral_sub hint_exp (integrable_const (1 : ℂ)), hc1]
          simp
        rw [h1, h2, smul_add]
        have hcancel : ((ν univ).toReal)⁻¹ • ((ν univ).toReal : ℂ) = 1 := by
          rw [Complex.real_smul]
          exact_mod_cast inv_mul_cancel₀ hlamne
        rw [hcancel]
        simp
      rw [hchar ξ, hcharμ, hrreal]
      set I : ℂ := ∫ z, Complex.exp ((↑(ξ * z) : ℂ) * Complex.I) - 1 ∂ν with hIdef
      rw [Complex.real_smul]
      congr 1
      have hcast : ((ν univ).toReal : ℂ) ≠ 0 := by exact_mod_cast hlamne
      push_cast
      field_simp
    · -- Laplace transform
      intro θ hθ
      have hθ0 : (0 : ℝ) ≤ θ := hθ
      -- finiteness of the ν-lintegral of exp(θz)
      have hsmexp : AEStronglyMeasurable (fun z : ℝ => Real.exp (θ * z)) ν := by
        apply Continuous.aestronglyMeasurable
        fun_prop
      have hbound_exp : ∀ᵐ z ∂ν, ‖Real.exp (θ * z)‖ ≤ 1 := by
        filter_upwards [hae0] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        have : θ * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 hz
        calc Real.exp (θ * z) ≤ Real.exp 0 := Real.exp_le_exp.mpr this
          _ = 1 := Real.exp_zero
      have hint_expR : Integrable (fun z : ℝ => Real.exp (θ * z)) ν :=
        Integrable.of_bound hsmexp 1 hbound_exp
      have hLν_ne : (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂ν) ≠ ⊤ := by
        have hle : (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂ν) ≤ ν univ := by
          have h1 : (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂ν) ≤
              ∫⁻ z, (1 : ℝ≥0∞) ∂ν := by
            apply lintegral_mono_ae
            filter_upwards [hae0] with z hz
            have hzθ : θ * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 hz
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by
              calc Real.exp (θ * z) ≤ Real.exp 0 := Real.exp_le_exp.mpr hzθ
                _ = 1 := Real.exp_zero)
          refine h1.trans_eq ?_
          simp
        exact ne_top_of_le_ne_top hlamtop hle
      -- M = toReal of the μ-lintegral
      set M : ℝ := (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂μ).toReal with hMdef
      have hLμ_ne : (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂μ) ≠ ⊤ := by
        rw [hμdef, lintegral_smul_measure, smul_eq_mul]
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hlam0) hLν_ne
      have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
      have hμM : (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂μ) = ENNReal.ofReal M := by
        rw [hMdef, ENNReal.ofReal_toReal hLμ_ne]
      have hexp := Noba2021.Bridges.compoundPoissonSeriesExponentialMoment μ r θ M hM_nonneg hμM
      -- real Bochner integral of exp(θz)-1 over ν in terms of Lν.toReal
      have hIntExp : (∫ z, Real.exp (θ * z) ∂ν) =
          (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂ν).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => (Real.exp_pos _).le) hsmexp
      have hIntSub : (∫ z, Real.exp (θ * z) - 1 ∂ν) =
          (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂ν).toReal - (ν univ).toReal := by
        have hc1R : (∫ _z : ℝ, (1 : ℝ) ∂ν) = (ν univ).toReal := by
          simp [integral_const, measureReal_def]
        rw [integral_sub hint_expR (integrable_const (1 : ℝ)), hIntExp, hc1R]
      -- M in terms of Lν.toReal
      have hMval : M = ((ν univ).toReal)⁻¹ *
          (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z)) ∂ν).toReal := by
        rw [hMdef, hμdef, lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_inv]
      have hrate : (r : ℝ) * (M - 1) =
          (t : ℝ) * (∫ z, Real.exp (θ * z) - 1 ∂ν) := by
        rw [hrreal, hMval, hIntSub]
        field_simp
      rw [hexp, hrate]
