-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_kernel
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T17:18:00.83155+00:00
-- url     : https://prove2.me/submissions/b4908fc5-12f5-4b90-9820-9a68ad4b4861

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (L : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => β ^ 2 * G β - β * f 0) atTop (𝓝 L) →
  ∀ p : Polynomial ℝ, p.coeff 0 = 0 →
    Tendsto (fun β : ℝ => β ^ 2 * ∫ x in Set.Ioi (0 : ℝ),
        p.eval (Real.exp (-β * x)) * (f x - f 0) ∂volume) atTop
      (𝓝 (L * ∫ t in Set.Ioi (0 : ℝ), t * p.eval (Real.exp (-t)) ∂volume)) := by
  intro f β₀ G L hf hcont hmono hLap hΦ p hp0
  have hg_nonneg : ∀ x ∈ Set.Ioi (0:ℝ), 0 ≤ f x - f 0 := by
    intro x hx
    have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx.le
    linarith
  have hk1 : ∀ k ∈ p.support, 1 ≤ k := by
    intro k hk
    have hk0 : k ≠ 0 := fun h =>
      (Polynomial.mem_support_iff.1 hk) (h ▸ hp0)
    omega
  set β₁ : ℝ := max β₀ 1 + 1 with hβ₁def
  have hβ₁m : max β₀ 0 < β₁ := by
    rw [hβ₁def]
    have h1 : max β₀ (0:ℝ) ≤ max β₀ 1 := max_le_max le_rfl (by norm_num)
    linarith
  have hβ₁ge : ∀ β : ℝ, β₁ ≤ β → (1:ℝ) ≤ β := by
    intro β hβ
    have h1 : (1:ℝ) ≤ max β₀ 1 := le_max_right β₀ 1
    linarith
  have hexpint : ∀ β : ℝ, 0 < β →
      ∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x) = 1 / β := by
    intro β hβ
    have h := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0 hβ
    rw [mul_zero, integral_exp_neg_Ioi_zero] at h
    have hform : (∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x))
        = ∫ x in Set.Ioi (0:ℝ), Real.exp (-(β * x)) := by
      congr 1
      funext x
      congr 1
      ring
    rw [hform, h]
    simp [one_div]
  have hginteg : ∀ β : ℝ, max β₀ 0 < β →
      IntegrableOn (fun x => Real.exp (-β * x) * (f x - f 0)) (Set.Ioi (0:ℝ)) volume ∧
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x) * (f x - f 0) ∂volume)
        = G β - f 0 / β := by
    intro β hβ
    have hβ0 : β₀ < β := lt_of_le_of_lt (le_max_left β₀ 0) hβ
    have hβpos : 0 < β := lt_of_le_of_lt (le_max_right β₀ 0) hβ
    obtain ⟨hIntf, hIntval⟩ := hLap β hβ0
    have hIntC : IntegrableOn (fun x => f 0 * Real.exp (-β * x)) (Set.Ioi (0:ℝ)) volume :=
      (exp_neg_integrableOn_Ioi 0 hβpos).const_mul (f 0)
    have hfun : (fun x => Real.exp (-β * x) * (f x - f 0))
        = (fun x => Real.exp (-β * x) * f x) - (fun x => f 0 * Real.exp (-β * x)) := by
      funext x
      simp [Pi.sub_apply]
      ring
    constructor
    · rw [hfun]
      exact hIntf.sub hIntC
    · have hval : ∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x) * (f x - f 0) ∂volume
          = ∫ x in Set.Ioi (0:ℝ),
            (Real.exp (-β * x) * f x - f 0 * Real.exp (-β * x)) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring)
      rw [hval, integral_sub hIntf hIntC, hIntval, integral_const_mul,
        hexpint β hβpos, mul_one_div]
  have hΦ' : Tendsto (fun β => β^2 * ∫ x in Set.Ioi (0:ℝ),
      Real.exp (-β * x) * (f x - f 0) ∂volume) atTop (𝓝 L) := by
    have hev : (fun β => β^2 * G β - β * f 0) =ᶠ[atTop]
        (fun β => β^2 * ∫ x in Set.Ioi (0:ℝ),
          Real.exp (-β * x) * (f x - f 0) ∂volume) := by
      filter_upwards [eventually_ge_atTop (max β₀ 0 + 1)] with β hβ
      have hβm : max β₀ 0 < β := lt_of_lt_of_le (lt_add_one _) hβ
      have hβpos : 0 < β := lt_of_le_of_lt (le_max_right β₀ 0) hβm
      rw [(hginteg β hβm).2]
      field_simp
    exact hΦ.congr' hev
  have hk_int : ∀ k : ℕ, 1 ≤ k → ∀ β : ℝ, β₁ ≤ β →
      IntegrableOn (fun x => (Real.exp (-β * x))^k * (f x - f 0))
        (Set.Ioi (0:ℝ)) volume := by
    intro k hk β hβ
    have hβpos : (0:ℝ) ≤ β := by linarith [hβ₁ge β hβ]
    have hkβ : β₁ ≤ (k:ℝ) * β := by
      calc β₁ ≤ β := hβ
      _ = 1 * β := (one_mul β).symm
      _ ≤ (k:ℝ) * β :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hβpos
    have hcontk : ContinuousOn (fun x => (Real.exp (-β * x))^k * (f x - f 0))
        (Set.Ioi (0:ℝ)) := by
      have hexp : Continuous (fun x : ℝ => Real.exp (-β * x)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hfg : ContinuousOn (fun x => f x - f 0) (Set.Ioi (0:ℝ)) :=
        (hcont.sub continuousOn_const).mono Set.Ioi_subset_Ici_self
      exact (hexp.pow k).continuousOn.mul hfg
    apply Integrable.mono' (hginteg β₁ hβ₁m).1
      (hcontk.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnn1 : (0:ℝ) ≤ (Real.exp (-β * x))^k * (f x - f 0) :=
      mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (hg_nonneg x hx)
    have hnn2 : (0:ℝ) ≤ Real.exp (-β₁ * x) * (f x - f 0) :=
      mul_nonneg (Real.exp_nonneg _) (hg_nonneg x hx)
    simp only [Real.norm_eq_abs, abs_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    apply mul_le_mul_of_nonneg_right _ (hg_nonneg x hx)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hx0 : 0 ≤ x := hx.le
    have h3 : β₁ * x ≤ (k:ℝ) * β * x := mul_le_mul_of_nonneg_right hkβ hx0
    have h4 : (k:ℝ) * (-β * x) = -((k:ℝ) * β * x) := by ring
    have h5 : -β₁ * x = -(β₁ * x) := by ring
    rw [h4, h5]
    linarith
  have heval : ∀ (y : ℝ), p.eval y
      = ∑ k ∈ p.support, p.coeff k * y^k := by
    intro y
    rw [Polynomial.eval_eq_sum]
    rfl
  have hΨ : ∀ β : ℝ, β₁ ≤ β →
      β^2 * ∫ x in Set.Ioi (0:ℝ), p.eval (Real.exp (-β * x)) * (f x - f 0) ∂volume
      = ∑ k ∈ p.support, p.coeff k
          * (β^2 * ∫ x in Set.Ioi (0:ℝ), (Real.exp (-β * x))^k * (f x - f 0) ∂volume) := by
    intro β hβ
    have heq : (fun x => p.eval (Real.exp (-β * x)) * (f x - f 0))
        = fun x => ∑ k ∈ p.support,
            p.coeff k * ((Real.exp (-β * x))^k * (f x - f 0)) := by
      funext x
      rw [heval, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    calc β^2 * ∫ x in Set.Ioi (0:ℝ), p.eval (Real.exp (-β * x)) * (f x - f 0) ∂volume
        = β^2 * ∑ k ∈ p.support,
            ∫ x in Set.Ioi (0:ℝ),
              p.coeff k * ((Real.exp (-β * x))^k * (f x - f 0)) ∂volume := by
          congr 1
          rw [heq]
          exact integral_finsetSum p.support
            (fun k hk => (hk_int k (hk1 k hk) β hβ).const_mul _)
      _ = ∑ k ∈ p.support, p.coeff k
            * (β^2 * ∫ x in Set.Ioi (0:ℝ),
                (Real.exp (-β * x))^k * (f x - f 0) ∂volume) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by
            rw [integral_const_mul]
            ring)
  have hterm : ∀ k ∈ p.support,
      Tendsto (fun β => p.coeff k
        * (β^2 * ∫ x in Set.Ioi (0:ℝ), (Real.exp (-β * x))^k * (f x - f 0) ∂volume))
        atTop (𝓝 (p.coeff k * (L / (k:ℝ)^2))) := by
    intro k hk
    have hk1k : 1 ≤ k := hk1 k hk
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk1k
    have hkid : ∀ β : ℝ, β₁ ≤ β →
        β^2 * ∫ x in Set.Ioi (0:ℝ), (Real.exp (-β * x))^k * (f x - f 0) ∂volume
        = ((fun γ => γ^2 * ∫ x in Set.Ioi (0:ℝ),
            Real.exp (-γ * x) * (f x - f 0) ∂volume) ((k:ℝ) * β)) / (k:ℝ)^2 := by
      intro β hβ
      have hIntform : ∫ x in Set.Ioi (0:ℝ), (Real.exp (-β * x))^k * (f x - f 0) ∂volume
          = ∫ x in Set.Ioi (0:ℝ), Real.exp (-((k:ℝ) * β) * x) * (f x - f 0) ∂volume := by
        congr 1
        funext x
        congr 1
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hIntform]
      field_simp
    have hlim1 : Tendsto (fun β => (fun γ => γ^2 * ∫ x in Set.Ioi (0:ℝ),
        Real.exp (-γ * x) * (f x - f 0) ∂volume) ((k:ℝ) * β)) atTop (𝓝 L) :=
      hΦ'.comp (tendsto_id.const_mul_atTop hkpos)
    have hlim2 : Tendsto (fun β => (fun γ => γ^2 * ∫ x in Set.Ioi (0:ℝ),
        Real.exp (-γ * x) * (f x - f 0) ∂volume) ((k:ℝ) * β) / (k:ℝ)^2)
        atTop (𝓝 (L / (k:ℝ)^2)) :=
      hlim1.div_const _
    have hev3 : (fun β => (fun γ => γ^2 * ∫ x in Set.Ioi (0:ℝ),
        Real.exp (-γ * x) * (f x - f 0) ∂volume) ((k:ℝ) * β) / (k:ℝ)^2)
        =ᶠ[atTop] (fun β => β^2 * ∫ x in Set.Ioi (0:ℝ),
          (Real.exp (-β * x))^k * (f x - f 0) ∂volume) := by
      filter_upwards [eventually_ge_atTop β₁] with β hβ
      exact (hkid β hβ).symm
    have hlim3 : Tendsto (fun β => β^2 * ∫ x in Set.Ioi (0:ℝ),
        (Real.exp (-β * x))^k * (f x - f 0) ∂volume) atTop (𝓝 (L / (k:ℝ)^2)) :=
      hlim2.congr' hev3
    exact hlim3.const_mul (p.coeff k)
  have htmom_int : ∀ k : ℕ, 1 ≤ k →
      IntegrableOn (fun t => t * (Real.exp (-t))^k) (Set.Ioi (0:ℝ)) volume := by
    intro k hk
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    have hcontm : Continuous (fun t : ℝ => t * (Real.exp (-t))^k) :=
      continuous_id.mul ((Real.continuous_exp.comp continuous_neg).pow k)
    apply Integrable.mono' ((exp_neg_integrableOn_Ioi 0
      (show (0:ℝ) < 1/2 by norm_num)).const_mul (2/(k:ℝ)))
      hcontm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := ht.le
    have hnn1 : (0:ℝ) ≤ t * (Real.exp (-t))^k :=
      mul_nonneg ht0 (pow_nonneg (Real.exp_nonneg _) _)
    have hnn2 : (0:ℝ) ≤ (2/(k:ℝ)) * Real.exp (-(1/2 : ℝ) * t) :=
      mul_nonneg (by positivity : (0:ℝ) ≤ 2/(k:ℝ)) (Real.exp_nonneg _)
    simp only [Real.norm_eq_abs, abs_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    have e1 : (Real.exp (-t))^k = Real.exp (-(k:ℝ) * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have e2 : (t:ℝ) ≤ (2/(k:ℝ)) * Real.exp ((k:ℝ) * t - t / 2) := by
      have hstep : (k:ℝ) * t / 2 ≤ Real.exp ((k:ℝ) * t / 2) := by
        have h := Real.add_one_le_exp ((k:ℝ) * t / 2)
        linarith
      have hstep2 : Real.exp ((k:ℝ) * t / 2) ≤ Real.exp ((k:ℝ) * t - t / 2) := by
        apply Real.exp_le_exp.2
        have htk : t ≤ (k:ℝ) * t :=
          le_mul_of_one_le_left ht0 (by exact_mod_cast hk)
        linarith
      calc t = (2/(k:ℝ)) * ((k:ℝ) * t / 2) := by field_simp
      _ ≤ (2/(k:ℝ)) * Real.exp ((k:ℝ) * t / 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ (2/(k:ℝ)) * Real.exp ((k:ℝ) * t - t / 2) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
    calc t * (Real.exp (-t))^k = t * Real.exp (-(k:ℝ) * t) := by rw [e1]
    _ ≤ (2/(k:ℝ)) * Real.exp ((k:ℝ) * t - t / 2) * Real.exp (-(k:ℝ) * t) :=
        mul_le_mul_of_nonneg_right e2 (Real.exp_nonneg _)
    _ = (2/(k:ℝ)) * (Real.exp ((k:ℝ) * t - t / 2) * Real.exp (-(k:ℝ) * t)) := by ring
    _ = (2/(k:ℝ)) * Real.exp (-(1/2 : ℝ) * t) := by
        rw [← Real.exp_add]
        ring_nf
  have htmom_val : ∀ k : ℕ, 1 ≤ k →
      ∫ t in Set.Ioi (0:ℝ), t * (Real.exp (-t))^k ∂volume = 1 / (k:ℝ)^2 := by
    intro k hk
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    have hcong : ∫ t in Set.Ioi (0:ℝ), t * (Real.exp (-t))^k ∂volume
        = ∫ t in Set.Ioi (0:ℝ), t ^ ((2:ℝ) - 1) * Real.exp (-((k:ℝ) * t)) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      show t * (Real.exp (-t))^k
        = t ^ ((2:ℝ) - 1) * Real.exp (-((k:ℝ) * t))
      have e1 : (Real.exp (-t))^k = Real.exp (-((k:ℝ) * t)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [e1]
      congr 1
      have h21 : (2:ℝ) - 1 = 1 := by norm_num
      rw [h21, Real.rpow_one]
    rw [hcong, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2) hkpos]
    have hG : Real.Gamma (2:ℝ) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    rw [hG, mul_one, show (2:ℝ) = ((2:ℕ):ℝ) by norm_cast, Real.rpow_natCast,
      div_pow, one_pow]
  have hRHS : ∫ t in Set.Ioi (0:ℝ), t * p.eval (Real.exp (-t)) ∂volume
      = ∑ k ∈ p.support, p.coeff k * (1 / (k:ℝ)^2) := by
    have hptwise : ∀ t : ℝ, t * p.eval (Real.exp (-t))
        = ∑ k ∈ p.support, p.coeff k * (t * (Real.exp (-t))^k) := by
      intro t
      rw [heval, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hstep : ∫ t in Set.Ioi (0:ℝ), t * p.eval (Real.exp (-t)) ∂volume
        = ∫ t in Set.Ioi (0:ℝ),
            ∑ k ∈ p.support, p.coeff k * (t * (Real.exp (-t))^k) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => hptwise t)
    rw [hstep, integral_finsetSum p.support
      (fun k hk => (htmom_int k (hk1 k hk)).const_mul _)]
    exact Finset.sum_congr rfl (fun k hk => by
      rw [integral_const_mul, htmom_val k (hk1 k hk)])
  have hlim : Tendsto (fun β => ∑ k ∈ p.support, p.coeff k
      * (β^2 * ∫ x in Set.Ioi (0:ℝ), (Real.exp (-β * x))^k * (f x - f 0) ∂volume))
      atTop (𝓝 (∑ k ∈ p.support, p.coeff k * (L / (k:ℝ)^2))) :=
    tendsto_finsetSum _ (fun k hk => hterm k hk)
  have htarget : L * ∫ t in Set.Ioi (0:ℝ), t * p.eval (Real.exp (-t)) ∂volume
      = ∑ k ∈ p.support, p.coeff k * (L / (k:ℝ)^2) := by
    rw [hRHS, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hevfin : (fun β => ∑ k ∈ p.support, p.coeff k
      * (β^2 * ∫ x in Set.Ioi (0:ℝ), (Real.exp (-β * x))^k * (f x - f 0) ∂volume))
      =ᶠ[atTop] (fun β => β^2 * ∫ x in Set.Ioi (0:ℝ),
        p.eval (Real.exp (-β * x)) * (f x - f 0) ∂volume) := by
    filter_upwards [eventually_ge_atTop β₁] with β hβ
    exact (hΨ β hβ).symm
  rw [htarget]
  exact Filter.Tendsto.congr' hevfin hlim
