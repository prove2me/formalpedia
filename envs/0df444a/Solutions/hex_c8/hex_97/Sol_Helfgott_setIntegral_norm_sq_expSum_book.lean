-- Prove2me | solution 1 for Helfgott.setIntegral_norm_sq_expSum_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T10:53:48.296804+00:00
-- url     : https://prove2.me/submissions/d5c9646b-eaa6-455a-bd62-7457eb3e76dc

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc

open Complex MeasureTheory Set intervalIntegral Finset Filter Topology

namespace Helfgott

/-- 加法特征 `e(t) = exp(2πit)`。 -/
noncomputable def eR (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem eR_add (s t : ℝ) : eR (s + t) = eR s * eR t := by
  simp only [eR, ofReal_add, mul_add, Complex.exp_add]

theorem eR_zero : eR 0 = 1 := by simp [eR]

theorem continuous_eR : Continuous eR := by unfold eR; fun_prop

theorem norm_eR (t : ℝ) : ‖eR t‖ = 1 := by unfold eR; simp [Complex.norm_exp]

theorem conj_eR (t : ℝ) : (starRingEnd ℂ) (eR t) = eR (-t) := by
  simp only [eR, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, map_ofNat, ofReal_neg]
  ring_nf

/-- 正交性：`∫₀¹ e(kα) dα = [k = 0]`。 -/
theorem integral_eR_int (k : ℤ) :
    ∫ α in (0:ℝ)..1, eR (k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eR_zero]
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, I_ne_zero, this]
    have : (fun α : ℝ => eR (k * α)) = fun α : ℝ => Complex.exp ((2 * Real.pi * I * k) * α) := by
      funext α; simp only [eR]; push_cast; ring_nf
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * I * k * ((1:ℝ):ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; push_cast; ring_nf
    simp only [ofReal_one, mul_one] at h1
    simp [h1]

theorem integral_const_mul_eR_int (z : ℂ) (k : ℤ) :
    ∫ α in (0:ℝ)..1, z * eR (k * α) = if k = 0 then z else 0 := by
  rw [intervalIntegral.integral_const_mul, integral_eR_int]
  split_ifs <;> simp

theorem intervalIntegrable_const_mul_eR (z : ℂ) (k : ℤ) :
    IntervalIntegrable (fun α : ℝ => z * eR (k * α)) volume 0 1 :=
  (continuous_const.mul (continuous_eR.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem integral_sum_eR {ι : Type*} (s : Finset ι) (z : ι → ℂ) (k : ι → ℤ) :
    ∫ α in (0:ℝ)..1, ∑ i ∈ s, z i * eR (k i * α) = ∑ i ∈ s, if k i = 0 then z i else 0 := by
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_const_mul_eR (z i) (k i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul_eR_int _ _

/-- 有限指数和。 -/
noncomputable def sumExpr (N : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), a n * eR (n * α)

theorem continuous_sumExpr (N : ℕ) (a : ℕ → ℂ) : Continuous (sumExpr N a) := by
  unfold sumExpr
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_eR.comp (continuous_const.mul continuous_id))

/-- 有限情形的 Parseval 恒等式。 -/
theorem integral_norm_sq_sumExpr (N : ℕ) (a : ℕ → ℂ) :
    ∫ α in (0:ℝ)..1, ‖sumExpr N a α‖ ^ 2 = ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by
  set R := Finset.range (N + 1)
  have key : ∀ α : ℝ, ((‖sumExpr N a α‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ R ×ˢ R, a t.1 * (starRingEnd ℂ) (a t.2) * eR (((t.1 : ℤ) - t.2 : ℤ) * α) := by
    intro α
    rw [ofReal_pow, ← Complex.mul_conj', sumExpr, map_sum, sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, conj_eR]
    have : (((m : ℤ) - n : ℤ) : ℝ) * α = m * α + -(n * α) := by push_cast; ring
    rw [this, eR_add]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [key]
  rw [integral_sum_eR, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single m]
  · simp [Complex.mul_conj']
  · intro n _ hnm
    have : ((m : ℤ) - n) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (Ne.symm hnm)
    simp [this]
  · intro h; exact absurd ‹m ∈ R› h

lemma eR_eq_fourier_apply {n : ℤ} {x : ℝ} :
    eR ((n : ℝ) * x) = (fourier n : AddCircle (1 : ℝ) → ℂ) ((x : ℝ) : AddCircle (1 : ℝ)) := by
  rw [fourier_coe_apply (T := 1)]
  simp only [eR]
  congr 1
  push_cast
  ring

lemma expSum_coe_eq {a : ℕ → ℂ} (β : ℝ) :
    expSum a (((β : ℝ)) : AddCircle (1 : ℝ)) = ∑' n : ℕ, a n * eR (n * β) := by
  unfold expSum
  refine tsum_congr fun n => ?_
  congr 1
  exact eR_eq_fourier_apply.symm

lemma continuous_expSum_coe {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Continuous fun β : ℝ => expSum a (((β : ℝ)) : AddCircle (1 : ℝ)) := by
  have h1 : Continuous (expSum a) := by
    have hf : ∀ n : ℕ, Continuous (fun α : AddCircle (1 : ℝ) => a n * (fourier (n : ℤ) α : ℂ)) :=
      fun n => by fun_prop
    have h := continuous_tsum hf ha (fun n α => by
      have hle : ‖a n * (fourier (n : ℤ) α : ℂ)‖ ≤ ‖a n‖ := by
        have hz : ‖(fourier (n : ℤ) α : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
        rw [norm_mul, hz, mul_one]
      exact hle)
    have key : (fun x : AddCircle (1 : ℝ) => ∑' n : ℕ,
        a n * (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) x) = expSum a := by
      funext x
      simp only [expSum]
    rw [← key]
    exact h
  exact h1.comp (by fun_prop : Continuous fun β : ℝ => (((β : ℝ)) : AddCircle (1 : ℝ)))

lemma summable_norm_sq_of_summable_norm {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Summable fun n => ‖a n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (ha.mul_left (∑' m, ‖a m‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (ha.le_tsum n fun m _ => norm_nonneg (a m)) (norm_nonneg _)

lemma norm_sumExpr_le (N : ℕ) {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (α : ℝ) :
    ‖sumExpr N a α‖ ≤ ∑' n, ‖a n‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul, norm_eR, mul_one]
  exact ha.sum_le_tsum _ fun n _ => norm_nonneg _

end Helfgott

open Helfgott

theorem solution {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    ∫ β in Ioc (0 : ℝ) 1, ‖expSum a ((((β : ℝ)) : AddCircle (1 : ℝ)))‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
  classical
  set B := ∑' n, ‖a n‖ with hB
  have hpt : ∀ β : ℝ, Tendsto (fun N : ℕ => ‖sumExpr N a β‖ ^ 2) atTop
      (𝓝 (‖expSum a ((((β : ℝ)) : AddCircle (1 : ℝ)))‖ ^ 2)) := by
    intro β
    have hs : Summable fun n : ℕ => a n * eR (n * β) :=
      Summable.of_norm (by simpa only [norm_mul, norm_eR, mul_one] using ha)
    have h1 := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (N + 1), a i * eR (i * β)) atTop
        (𝓝 (∑' i, a i * eR (i * β))) := by
      simpa [Function.comp_def] using h1
    have h3 := ((continuous_norm.pow 2).tendsto _).comp h2
    simpa [Function.comp_def, sumExpr, expSum_coe_eq] using h3
  have hlim : Tendsto (fun N : ℕ => ∫ β in Ioc (0:ℝ) 1, ‖sumExpr N a β‖ ^ 2) atTop
      (𝓝 (∫ β in Ioc (0:ℝ) 1, ‖expSum a ((((β : ℝ)) : AddCircle (1 : ℝ)))‖ ^ 2)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun N => ((continuous_sumExpr N a).norm.pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun N => Eventually.of_forall fun β => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖sumExpr N a β‖ ^ 2)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sumExpr_le N ha β) 2)
      (Eventually.of_forall hpt)
  have hfun : (fun N : ℕ => ∫ β in Ioc (0:ℝ) 1, ‖sumExpr N a β‖ ^ 2) =
      fun N => ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by
    funext N
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact integral_norm_sq_sumExpr N a
  rw [hfun] at hlim
  have h2 := (summable_norm_sq_of_summable_norm ha).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim h2
