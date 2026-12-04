-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:26:09.74617+00:00
-- url     : https://prove2.me/submissions/183f5da2-9599-40cd-a8c4-ebc7b2e1c71f

import Mathlib
import Definitions.hex_5c.hex_07.Def_Kyprianou_Ch08_ScaleFramework
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (c : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => β * G β) atTop (𝓝 c) →
  f 0 = c := by
  intro f β₀ G c hf0 hcont hmono hG hlim
  have hexpI : ∀ β : ℝ, β ≠ 0 → ∀ δ : ℝ, 0 ≤ δ →
      ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) ∂volume = (1 - Real.exp (-β * δ)) / β := by
    intro β hβne δ hδ
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t => -Real.exp (-β * t) / β)
        (Real.exp (-β * x)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => -β * t) (-β) x := by
        simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul (-β)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-β * t)) (Real.exp (-β * x) * -β) x := h1.exp
      have h4 := (h2.div_const β).neg
      have hdv : -(Real.exp (-β * x) * -β / β) = Real.exp (-β * x) := by
        field_simp
      rw [hdv] at h4
      have h5 : (fun t => -Real.exp (-β * t) / β) = (fun t => -(Real.exp (-β * t) / β)) := by
        funext t
        rw [neg_div]
      rwa [h5]
    rw [← intervalIntegral.integral_of_le hδ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ
      ((by fun_prop : Continuous fun x : ℝ => -Real.exp (-β * x) / β).continuousOn)
      (fun x _ => hderiv x)
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-β * x)).intervalIntegrable 0 δ)]
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  have key : Tendsto (fun β : ℝ => β * G β) atTop (𝓝 (f 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcontW : ContinuousWithinAt f (Set.Ici (0 : ℝ)) 0 := hcont 0 (by simp)
    obtain ⟨δ₀, hδ₀0, hδε⟩ := Metric.tendsto_nhdsWithin_nhds.1 hcontW (ε / 2) (by linarith)
    set δ : ℝ := δ₀ / 2 with hδdef
    have hδ0 : (0 : ℝ) < δ := by linarith
    have hfδ : f δ - f 0 < ε / 2 := by
      have h := hδε (Set.mem_Ici.2 hδ0.le) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
        linarith)
      rw [Real.dist_eq] at h
      have h2 : f δ - f 0 ≤ |f δ - f 0| := le_abs_self _
      linarith
    have hf0δ : f 0 ≤ f δ := hmono (by simp) (Set.mem_Ici.2 hδ0.le) hδ0.le
    obtain ⟨B₀, hB₀⟩ := Metric.tendsto_atTop.1 hlim 1 one_pos
    set C : ℝ := |f 0| + |f δ| + 4 * |c| + 4 with hC
    refine ⟨max (max (2 * B₀) (2 * (β₀ + 1))) (max 1 (C / ((ε / 2) * δ))), fun β hβ => ?_⟩
    have hβa : 2 * B₀ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
    have hβb : 2 * (β₀ + 1) ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
    have hβc : 1 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
    have hβd : C / ((ε / 2) * δ) ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
    have hβpos : (0 : ℝ) < β := by linarith
    have hβgt : β₀ < β := by
      by_cases h : β₀ < 1
      · linarith
      · have h1 : (1 : ℝ) ≤ β₀ := not_lt.1 h
        linarith
    have hβhalf : β₀ < β / 2 := by linarith
    have hβne : β ≠ 0 := ne_of_gt hβpos
    have hβδ : (0 : ℝ) < β * δ := mul_pos hβpos hδ0
    have hmid : |β * G (β / 2)| ≤ 2 * |c| + 2 := by
      have h1 : dist ((β / 2) * G (β / 2)) c < 1 := hB₀ (β / 2) (by linarith)
      rw [Real.dist_eq] at h1
      have h2 : |(β / 2) * G (β / 2)| ≤ |c| + |(β / 2) * G (β / 2) - c| := by
        have h := abs_add_le ((β / 2) * G (β / 2) - c) c
        have e : (β / 2) * G (β / 2) - c + c = (β / 2) * G (β / 2) := by ring
        rw [e] at h
        linarith [h]
      have h3 : β * G (β / 2) = 2 * ((β / 2) * G (β / 2)) := by ring
      rw [h3, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith [h1, h2]
    have hE : ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) ∂volume = (1 - Real.exp (-β * δ)) / β :=
      hexpI β hβne δ hδ0.le
    have he0 : (0 : ℝ) < Real.exp (-β * δ) := Real.exp_pos _
    have he1 : Real.exp (-β * δ) ≤ 1 := by
      have h : -β * δ ≤ 0 := by
        have h2 := mul_nonneg hβpos.le hδ0.le
        linarith
      exact Real.exp_le_one_iff.2 h
    have heinv : Real.exp (-β * δ) ≤ 1 / (β * δ) := by
      have h1 : β * δ ≤ Real.exp (β * δ) := by
        have h := Real.add_one_le_exp (β * δ)
        linarith
      have h3 : -β * δ = -(β * δ) := by ring
      rw [h3, Real.exp_neg]
      calc (Real.exp (β * δ))⁻¹ ≤ (β * δ)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) hβδ).2 h1
        _ = 1 / (β * δ) := by rw [one_div]
    have heinv2 : Real.exp (-β * δ / 2) ≤ 2 / (β * δ) := by
      have h1 : β * δ / 2 ≤ Real.exp (β * δ / 2) := by
        have h := Real.add_one_le_exp (β * δ / 2)
        linarith
      have h2 : (0 : ℝ) < β * δ / 2 := by linarith
      have h3 : -β * δ / 2 = -(β * δ / 2) := by ring
      rw [h3, Real.exp_neg]
      calc (Real.exp (β * δ / 2))⁻¹ ≤ (β * δ / 2)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) h2).2 h1
        _ = 2 / (β * δ) := by first | (field_simp; ring) | field_simp
    have hIntβ : IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume :=
      (hG β hβgt).1
    have hIntβ2 : IntegrableOn (fun x : ℝ => Real.exp (-(β / 2) * x) * f x) (Set.Ioi (0 : ℝ)) volume :=
      (hG (β / 2) hβhalf).1
    have hIntHead : IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioc 0 δ) volume :=
      hIntβ.mono_set (fun x hx => hx.1)
    have hIntTail : IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi δ) volume :=
      hIntβ.mono_set (Set.Ioi_subset_Ioi hδ0.le)
    have hIntExp : IntegrableOn (fun x : ℝ => Real.exp (-β * x)) (Set.Ioc 0 δ) volume :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-β * x)).integrableOn_Ioc
    have hhead_lo : f 0 * (1 - Real.exp (-β * δ))
        ≤ β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume := by
      have h1 : f 0 * ((1 - Real.exp (-β * δ)) / β)
          ≤ ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume := by
        have h2 : ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f 0 ∂volume
            ≤ ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume := by
          refine setIntegral_mono_on (hIntExp.mul_const _) hIntHead measurableSet_Ioc
            (fun x hx => ?_)
          exact mul_le_mul_of_nonneg_left
            (hmono (by simp) (Set.mem_Ici.2 hx.1.le) hx.1.le) (Real.exp_pos _).le
        rw [integral_mul_const, hE] at h2
        have h3 : (1 - Real.exp (-β * δ)) / β * f 0
            = f 0 * ((1 - Real.exp (-β * δ)) / β) := by ring
        rwa [h3] at h2
      calc f 0 * (1 - Real.exp (-β * δ))
          = β * (f 0 * ((1 - Real.exp (-β * δ)) / β)) := by field_simp
        _ ≤ β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume :=
            mul_le_mul_of_nonneg_left h1 hβpos.le
    have hhead_hi : β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume
        ≤ f δ * (1 - Real.exp (-β * δ)) := by
      have h1 : ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume
          ≤ f δ * ((1 - Real.exp (-β * δ)) / β) := by
        have h2 : ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume
            ≤ ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f δ ∂volume := by
          refine setIntegral_mono_on hIntHead (hIntExp.mul_const _) measurableSet_Ioc
            (fun x hx => ?_)
          exact mul_le_mul_of_nonneg_left
            (hmono (Set.mem_Ici.2 hx.1.le) (Set.mem_Ici.2 hδ0.le) hx.2)
            (Real.exp_pos _).le
        rw [integral_mul_const, hE] at h2
        have h3 : (1 - Real.exp (-β * δ)) / β * f δ
            = f δ * ((1 - Real.exp (-β * δ)) / β) := by ring
        rwa [h3] at h2
      calc β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume
          ≤ β * (f δ * ((1 - Real.exp (-β * δ)) / β)) :=
            mul_le_mul_of_nonneg_left h1 hβpos.le
        _ = f δ * (1 - Real.exp (-β * δ)) := by field_simp
    have htail_lo : 0 ≤ β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume :=
      mul_nonneg hβpos.le (setIntegral_nonneg measurableSet_Ioi
        (fun x _ => mul_nonneg (Real.exp_pos _).le (hf0 x)))
    have htail_hi : β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume
        ≤ 4 * (|c| + 1) / (β * δ) := by
      have step1 : ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume
          ≤ Real.exp (-β * δ / 2)
            * ∫ x in Set.Ioi δ, Real.exp (-(β / 2) * x) * f x ∂volume := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hIntTail
          ((hIntβ2.mono_set (Set.Ioi_subset_Ioi hδ0.le)).const_mul _) measurableSet_Ioi
          (fun x hx => ?_)
        have hle : Real.exp (-β * x)
            ≤ Real.exp (-β * δ / 2) * Real.exp (-(β / 2) * x) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h1 : (β / 2) * δ ≤ (β / 2) * x :=
            mul_le_mul_of_nonneg_left hx.le (by linarith)
          linarith
        calc Real.exp (-β * x) * f x
            ≤ (Real.exp (-β * δ / 2) * Real.exp (-(β / 2) * x)) * f x :=
              mul_le_mul_of_nonneg_right hle (hf0 x)
          _ = Real.exp (-β * δ / 2) * (Real.exp (-(β / 2) * x) * f x) := by ring
      have step2 : ∫ x in Set.Ioi δ, Real.exp (-(β / 2) * x) * f x ∂volume ≤ G (β / 2) := by
        rw [← (hG (β / 2) hβhalf).2]
        refine setIntegral_mono_set hIntβ2 ?_ (Set.Ioi_subset_Ioi hδ0.le).eventuallyLE
        exact Filter.Eventually.of_forall (fun x =>
          mul_nonneg (Real.exp_pos _).le (hf0 x))
      calc β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume
          ≤ β * (Real.exp (-β * δ / 2) * G (β / 2)) :=
            mul_le_mul_of_nonneg_left
              (le_trans step1 (mul_le_mul_of_nonneg_left step2 (Real.exp_pos _).le)) hβpos.le
        _ = Real.exp (-β * δ / 2) * (β * G (β / 2)) := by ring
        _ ≤ (2 / (β * δ)) * (2 * |c| + 2) :=
            le_trans (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hmid)
                (Real.exp_pos _).le)
              (mul_le_mul heinv2 (le_refl _)
                (by linarith [abs_nonneg c])
                (div_nonneg (by norm_num) hβδ.le))
        _ = 4 * (|c| + 1) / (β * δ) := by ring
    have hGsplit : β * G β
        = β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume
          + β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume := by
      have h := setIntegral_union
        (Set.disjoint_left.2 (fun x h1 h2 => (not_lt.2 h1.2) h2))
        measurableSet_Ioi hIntHead hIntTail
      have hunion : Set.Ioc 0 δ ∪ Set.Ioi δ = Set.Ioi (0 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi hδ0.le
      have h2 := congrArg (fun t : ℝ => β * t) h
      rw [mul_add] at h2
      rw [← (hG β hβgt).2, ← hunion]
      exact h2
    have hCβ : C / (β * δ) ≤ ε / 2 := by
      have h1 : C ≤ β * ((ε / 2) * δ) := by
        have h2 : C / ((ε / 2) * δ) * ((ε / 2) * δ) = C :=
          div_mul_cancel₀ C (by positivity)
        calc C = C / ((ε / 2) * δ) * ((ε / 2) * δ) := h2.symm
          _ ≤ β * ((ε / 2) * δ) :=
              mul_le_mul_of_nonneg_right hβd (by positivity)
      rw [div_le_iff₀ hβδ]
      have h3 : β * ((ε / 2) * δ) = ε / 2 * (β * δ) := by ring
      rwa [h3] at h1
    have hhead_abs : |β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume - f 0|
        ≤ (f δ - f 0) + (|f 0| + |f δ|) / (β * δ) := by
      rw [abs_le]
      constructor
      · have h5 : -(|f 0| / (β * δ))
            ≤ f 0 * (1 - Real.exp (-β * δ)) - f 0 := by
          have h6 : f 0 * (1 - Real.exp (-β * δ)) - f 0 = -(f 0 * Real.exp (-β * δ)) := by ring
          have h7 : f 0 * Real.exp (-β * δ) ≤ |f 0| / (β * δ) := by
            calc f 0 * Real.exp (-β * δ) ≤ |f 0| * Real.exp (-β * δ) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) he0.le
              _ ≤ |f 0| * (1 / (β * δ)) := mul_le_mul_of_nonneg_left heinv (abs_nonneg _)
              _ = |f 0| / (β * δ) := by rw [mul_one_div]
          rw [h6]
          linarith
        have h8 : |f 0| / (β * δ) ≤ (|f 0| + |f δ|) / (β * δ) :=
          (div_le_div_iff_of_pos_right hβδ).2 (by linarith [abs_nonneg (f δ)])
        linarith
      · have h5 : f δ * (1 - Real.exp (-β * δ)) - f 0
            ≤ (f δ - f 0) + |f δ| / (β * δ) := by
          have h6 : f δ * (1 - Real.exp (-β * δ)) - f 0
              = (f δ - f 0) - f δ * Real.exp (-β * δ) := by ring
          have h7 : -(f δ * Real.exp (-β * δ)) ≤ |f δ| / (β * δ) := by
            have h8 : f δ * Real.exp (-β * δ) ≥ -(|f δ| * (1 / (β * δ))) := by
              have h9 : |f δ| * (1 / (β * δ)) ≥ -(f δ * Real.exp (-β * δ)) := by
                calc -(f δ * Real.exp (-β * δ)) ≤ |f δ * Real.exp (-β * δ)| := neg_le_abs _
                  _ = |f δ| * Real.exp (-β * δ) := by
                      rw [abs_mul, abs_of_pos he0]
                  _ ≤ |f δ| * (1 / (β * δ)) := mul_le_mul_of_nonneg_left heinv (abs_nonneg _)
              linarith
            have h10 : |f δ| * (1 / (β * δ)) = |f δ| / (β * δ) := by rw [mul_one_div]
            linarith
          rw [h6]
          linarith
        have h8 : |f δ| / (β * δ) ≤ (|f 0| + |f δ|) / (β * δ) :=
          (div_le_div_iff_of_pos_right hβδ).2 (by linarith [abs_nonneg (f 0)])
        linarith
    have htot : |β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume
        + β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume - f 0|
        ≤ (f δ - f 0) + C / (β * δ) := by
      have h1 : β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume
          + β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume - f 0
          = (β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume - f 0)
            + β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume := by ring
      rw [h1]
      refine le_trans (abs_add_le _ _) ?_
      have h2 : |β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume|
          ≤ 4 * (|c| + 1) / (β * δ) := by
        rw [abs_of_nonneg htail_lo]
        exact htail_hi
      have h3 : (|f 0| + |f δ|) / (β * δ) + 4 * (|c| + 1) / (β * δ) = C / (β * δ) := by
        rw [← add_div, hC]
        ring_nf
      linarith
    rw [Real.dist_eq, hGsplit]
    calc |β * ∫ x in Set.Ioc 0 δ, Real.exp (-β * x) * f x ∂volume
          + β * ∫ x in Set.Ioi δ, Real.exp (-β * x) * f x ∂volume - f 0|
        ≤ (f δ - f 0) + C / (β * δ) := htot
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hfδ hCβ
      _ = ε := by ring
  exact (tendsto_nhds_unique hlim key).symm
