-- Prove2me | solution 2 for Kyprianou.Ch05.karamataMonotoneDensityInfinity
-- status  : ACCEPTED   (disprove)
-- author  : @daga2
-- created : 2026-12-03T01:16:23.713696+00:00
-- url     : https://prove2.me/submissions/c550b490-0670-434e-9731-5f68b49f815b

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Counterexample density: `1/t` on `(0,1]`, `1` elsewhere. -/
private noncomputable def ceu (x : Real) : Real := if x ∈ Set.Ioc 0 1 then x⁻¹ else 1

private noncomputable def ceU : Measure Real :=
  ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
    (fun x : Real => ENNReal.ofReal (ceu x))

private theorem ceu_meas : Measurable ceu := by
  unfold ceu
  exact Measurable.ite measurableSet_Ioc measurable_inv measurable_const

private theorem ceu_nonneg : ∀ x : Real, 0 ≤ x → 0 ≤ ceu x := by
  intro x _
  unfold ceu
  split_ifs with h
  · exact inv_nonneg.mpr (le_of_lt h.1)
  · exact one_pos.le

private theorem ceu_eq_one_of_one_le {x : Real} (hx : 1 ≤ x) : ceu x = 1 := by
  unfold ceu
  by_cases h : x ∈ Set.Ioc 0 1
  · rw [if_pos h]
    have hxe : x = 1 := le_antisymm h.2 hx
    rw [hxe]
    exact inv_one
  · rw [if_neg h]

private theorem ceu_mono : UltimatelyMonotone ceu := by
  refine ⟨1, Or.inl ?_⟩
  intro x hx y hy hxy
  rw [ceu_eq_one_of_one_le hx, ceu_eq_one_of_one_le hy]

private theorem ceu_ratio :
    Tendsto (fun x : Real => ceu x / (x ^ (1 - 1 : Real) * (fun _ : Real => 1) x / Real.Gamma 1))
      atTop (nhds 1) := by
  have hev : (fun x : Real => ceu x / (x ^ (1 - 1 : Real) * (fun _ : Real => 1) x / Real.Gamma 1))
      =ᶠ[atTop] fun _ : Real => 1 := by
    filter_upwards [eventually_ge_atTop (1 : Real)] with x hx
    rw [ceu_eq_one_of_one_le hx]
    simp [Real.Gamma_one]
  exact tendsto_const_nhds.congr' hev.symm

/-- The lintegral of `1/x` over `(0,1]` is infinite (logarithmic divergence). -/
private theorem lintegral_Ioc_inv_top :
    (∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (x⁻¹) ∂volume) = ⊤ := by
  have hbound : ∀ n : ℕ, ENNReal.ofReal (Real.log ((n : Real) + 1)) ≤
      ∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (x⁻¹) ∂volume := by
    intro n
    have hpos : (0 : Real) < 1 / ((n : Real) + 1) := by positivity
    have hle : (1 : Real) / ((n : Real) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : Real) < (n : Real) + 1)]
      have hnn : (0 : Real) ≤ (n : Real) := Nat.cast_nonneg n
      linarith
    have hsub : Set.Ioc (1 / ((n : Real) + 1)) 1 ⊆ Set.Ioc (0 : Real) 1 :=
      Set.Ioc_subset_Ioc (by positivity) le_rfl
    have hcont : ContinuousOn (fun x : Real => x⁻¹)
        (Set.Icc (1 / ((n : Real) + 1)) 1) := by
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx
      exact ne_of_gt (lt_of_lt_of_le hpos hx.1)
    have hint : IntegrableOn (fun x : Real => x⁻¹)
        (Set.Ioc (1 / ((n : Real) + 1)) 1) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hval : (∫ x in Set.Ioc (1 / ((n : Real) + 1)) 1, (x : Real)⁻¹ ∂volume)
        = Real.log ((n : Real) + 1) := by
      rw [← intervalIntegral.integral_of_le hle,
        integral_inv_of_pos hpos (by norm_num : (0 : Real) < 1), one_div_one_div]
    calc ENNReal.ofReal (Real.log ((n : Real) + 1))
        = ENNReal.ofReal (∫ x in Set.Ioc (1 / ((n : Real) + 1)) 1, (x : Real)⁻¹ ∂volume) := by
          rw [hval]
      _ = ∫⁻ x in Set.Ioc (1 / ((n : Real) + 1)) 1, ENNReal.ofReal (x⁻¹) ∂volume := by
          have hnn : (0 : Real → Real) ≤ᵐ[volume.restrict (Set.Ioc (1 / ((n : Real) + 1)) 1)]
              fun x => x⁻¹ :=
            (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
              inv_nonneg.mpr (le_of_lt (lt_trans hpos hx.1))
          exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn
      _ ≤ ∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (x⁻¹) ∂volume :=
          lintegral_mono_set hsub
  have hall : ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤
      ∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (x⁻¹) ∂volume := by
    intro r
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (r : ℝ))
    have hlog : (r : ℝ) < Real.log ((n : ℝ) + 1) := by
      have hexp : Real.exp (r : ℝ) < (n : ℝ) + 1 := by
        have hnr : (n : Real) > Real.exp (r : ℝ) := hn
        linarith
      rw [← Real.log_exp (r : ℝ)]
      exact Real.log_lt_log (by positivity) hexp
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := by simp
      _ ≤ ENNReal.ofReal (Real.log ((n : ℝ) + 1)) := by
          rw [ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by
            have hnn : (1 : Real) ≤ (n : Real) + 1 := by
              have := Nat.cast_nonneg (α := ℝ) n
              linarith
            exact hnn))]
          exact le_of_lt hlog
      _ ≤ ∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (x⁻¹) ∂volume := hbound n
  exact ENNReal.eq_top_of_forall_nnreal_le hall

/-- The Laplace transform of the counterexample measure is infinite. -/
private theorem ceu_laplace_top (θ : Real) (hθ : 0 < θ) :
    positiveLaplace ceU θ = ⊤ := by
  have hmeas : Measurable (fun x : Real => ENNReal.ofReal (ceu x)) :=
    ENNReal.measurable_ofReal.comp ceu_meas
  have hmeas2 : Measurable (fun x : Real => ENNReal.ofReal (Real.exp (-θ * x))) := by
    fun_prop
  have hmeas_inv : Measurable (fun x : Real => ENNReal.ofReal (x⁻¹)) := by
    fun_prop
  have h1 : positiveLaplace ceU θ
      = ∫⁻ x in Set.Ici (0 : Real), ENNReal.ofReal (Real.exp (-θ * x) * ceu x) ∂volume := by
    unfold positiveLaplace ceU
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hmeas hmeas2]
    apply lintegral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  rw [h1]
  have hmono : (∫⁻ x in Set.Ioc (0 : Real) 1,
        ENNReal.ofReal (Real.exp (-θ * x) * ceu x) ∂volume)
      ≤ ∫⁻ x in Set.Ici (0 : Real), ENNReal.ofReal (Real.exp (-θ * x) * ceu x) ∂volume :=
    lintegral_mono_set (fun x hx => le_of_lt hx.1)
  have hge : (∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (Real.exp (-θ) * x⁻¹) ∂volume)
      ≤ ∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (Real.exp (-θ * x) * ceu x) ∂volume := by
    apply lintegral_mono_ae
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun x hx => by
      have hxu : ceu x = x⁻¹ := by unfold ceu; rw [if_pos hx]
      have hexp : Real.exp (-θ) ≤ Real.exp (-θ * x) := by
        apply Real.exp_le_exp.mpr
        have hprod : (0 : Real) ≤ θ * (1 - x) :=
          mul_nonneg hθ.le (sub_nonneg.mpr hx.2)
        linarith
      apply ENNReal.ofReal_le_ofReal
      rw [hxu]
      exact mul_le_mul hexp (le_refl _) (inv_nonneg.mpr (le_of_lt hx.1)) (Real.exp_nonneg _)
  have htop2 : (∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (Real.exp (-θ) * x⁻¹) ∂volume)
      = ⊤ := by
    have hfac : (∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (Real.exp (-θ) * x⁻¹) ∂volume)
        = ENNReal.ofReal (Real.exp (-θ)) *
          ∫⁻ x in Set.Ioc (0 : Real) 1, ENNReal.ofReal (x⁻¹) ∂volume := by
      rw [← MeasureTheory.lintegral_const_mul _ hmeas_inv]
      apply lintegral_congr_ae
      filter_upwards with x
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hfac, lintegral_Ioc_inv_top, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact top_unique (htop2 ▸ hge.trans hmono)

private theorem ceu_not_laplace :
    ¬ Tendsto (fun theta : Real => (positiveLaplace ceU theta).toReal /
        (theta ^ (-(1 : Real)) * (fun _ : Real => 1) (1 / theta)))
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1) := by
  intro h
  have hev : (fun theta : Real => (positiveLaplace ceU theta).toReal /
        (theta ^ (-(1 : Real)) * (fun _ : Real => 1) (1 / theta)))
      =ᶠ[nhdsWithin (0 : Real) (Set.Ioi 0)] fun _ : Real => 0 := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [ceu_laplace_top θ hθ, ENNReal.toReal_top]
    simp
  have h0 : Tendsto (fun _ : Real => (0 : Real)) (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1) :=
    h.congr' hev
  have h0' : Tendsto (fun _ : Real => (0 : Real)) (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds (0 : Real)) := tendsto_const_nhds
  have h01 : (1 : Real) = 0 := tendsto_nhds_unique h0 h0'
  exact one_ne_zero h01

/-- Disproof of Theorem 5.14 as stated: the nonintegrable-origin counterexample.
    With `L ≡ 1`, `ρ = 1` and `u(t) = 1/t` on `(0,1]`, `u(t) = 1` on `[1,∞)`,
    every hypothesis holds and the density ratio is `1`, but the Laplace
    transform is infinite, so the Laplace ratio is `0`, not `1`. The classical
    theorem assumes local finiteness; the Lean statement omits it. (WillR's
    V2, `karamataMonotoneDensityInfinityV2`, restores measurability and local
    finiteness and is proved.) -/
theorem solution :
    ¬ (∀ (U : Measure Real) (u L : Real → Real) (rho : Real)
      (hL : SlowlyVaryingAtInfinity L) (hRho : 0 < rho)
      (hDensity : U =
        ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
          (fun x : Real => ENNReal.ofReal (u x)))
      (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
      (hEventuallyMonotone : UltimatelyMonotone u),
      (Tendsto
         (fun theta : Real =>
           (positiveLaplace U theta).toReal /
             (theta ^ (-rho) * L (1 / theta)))
         (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)) ↔
      (Tendsto
         (fun x : Real =>
           u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
         atTop (nhds 1))) := by
  push_neg
  refine ⟨ceU, ceu, fun _ => 1, 1, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · unfold SlowlyVaryingAtInfinity RegularlyVaryingAtInfinity
    constructor
    · intro x hx
      simp
    · intro lam hlam
      rw [Real.rpow_zero]
      exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun x => by simp)
  · norm_num
  · exact ceu_nonneg
  · exact ceu_mono
  · exact Or.inr ⟨ceu_not_laplace, ceu_ratio⟩
