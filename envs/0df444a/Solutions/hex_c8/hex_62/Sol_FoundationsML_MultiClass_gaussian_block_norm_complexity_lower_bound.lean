-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_block_norm_complexity_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:48:44.302386+00:00
-- url     : https://prove2.me/submissions/24c3857c-7c6a-421f-ab82-0f50911c270f

import Mathlib
import Theorems.hex_be.hex_ad.Thm_FoundationsML_MultiClass_gaussian_series_first_moment_lower_bound

open MeasureTheory ProbabilityTheory Finset Real

namespace R7Aux

lemma sum_rpow_le {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (r : ℝ) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : (∑ a ∈ s, f a) ^ r ≤ ∑ a ∈ s, f a ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a) (sum_nonneg fun b _ => hf b) hr0.le hr1).trans
      (by linarith)


end R7Aux

open R7Aux

theorem solution {n c d : ℕ} (hc : 1 ≤ c) (x : Fin n → EuclideanSpace ℝ (Fin d)) (q : ℝ)
    (hq : 1 ≤ q) :
    (2 : ℝ) ^ (-(1 : ℝ) / 2) * (c : ℝ) ^ (1 / q) * Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤
      ∫ ω, (∑ j, ‖∑ i, ω (i, j) • x i‖ ^ q) ^ (1 / q)
        ∂(Measure.pi fun _ : Fin n × Fin c => gaussianReal 0 1) := by
  set μ := Measure.pi fun _ : Fin n × Fin c => gaussianReal 0 1 with hμ
  have hq0 : 0 < q := by linarith
  set a : Fin c → (Fin n × Fin c → ℝ) → ℝ := fun j ω => ‖∑ i, ω (i, j) • x i‖ with ha
  have ha0 : ∀ j ω, 0 ≤ a j ω := fun j ω => norm_nonneg _
  set S := Real.sqrt (∑ i, ‖x i‖ ^ 2) with hS
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  -- each column via the platform lemma
  have hcol : ∀ j, Real.sqrt (2 / π) * S ≤ ∫ ω, a j ω ∂μ := by
    intro j
    have h := FoundationsML.MultiClass.gaussian_series_first_moment_lower_bound
      (ι := Fin n × Fin c) (d := d) (fun k => if k.2 = j then x k.1 else 0)
    have e1 : ∀ ω : Fin n × Fin c → ℝ,
        ∑ k, ω k • (if k.2 = j then x k.1 else 0) = ∑ i, ω (i, j) • x i := by
      intro ω
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [smul_ite, smul_zero]
      rw [sum_ite_eq', if_pos (mem_univ _)]
    have e2 : ∑ k : Fin n × Fin c, ‖(if k.2 = j then x k.1 else 0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
        ∑ i, ‖x i‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [apply_ite (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ 2), norm_zero,
        zero_pow two_ne_zero]
      rw [sum_ite_eq', if_pos (mem_univ _)]
    simp only [e1, e2] at h
    exact h
  -- integrability of columns
  have hcoord : ∀ k : Fin n × Fin c, Integrable (fun ω : Fin n × Fin c → ℝ => ω k) μ := fun k =>
    ((memLp_id_gaussianReal 1).comp_measurePreserving (measurePreserving_eval _ k)).integrable le_rfl
  have hcont : ∀ j, Continuous (a j) := fun j => by simp only [ha]; fun_prop
  have hint : ∀ j, Integrable (a j) μ := by
    intro j
    refine (integrable_finsetSum univ fun i _ => ((hcoord (i, j)).norm.mul_const ‖x i‖)).mono'
      (hcont j).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 j ω)]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun i _ => ?_
    rw [norm_smul]
  -- pointwise power-mean bounds
  have hup : ∀ ω, (∑ j, a j ω ^ q) ^ (1 / q) ≤ ∑ j, a j ω := by
    intro ω
    have h := sum_rpow_le univ (fun j => a j ω ^ q) (fun j => Real.rpow_nonneg (ha0 j ω) _) (1 / q)
      (by positivity) (by rw [div_le_one hq0]; exact hq)
    refine h.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [← Real.rpow_mul (ha0 j ω), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hlow : ∀ ω, (c : ℝ) ^ (1 / q - 1) * ∑ j, a j ω ≤ (∑ j, a j ω ^ q) ^ (1 / q) := by
    intro ω
    have hpm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (f := fun j => a j ω) hq
      (fun j _ => ha0 j ω)
    simp only [card_univ, Fintype.card_fin] at hpm
    have hA0 : 0 ≤ ∑ j, a j ω := sum_nonneg fun j _ => ha0 j ω
    have hB0 : 0 ≤ ∑ j, a j ω ^ q := sum_nonneg fun j _ => Real.rpow_nonneg (ha0 j ω) _
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hpm (by positivity : (0 : ℝ) ≤ 1 / q)
    rw [← Real.rpow_mul hA0, mul_one_div_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hB0, ← Real.rpow_mul (by positivity)] at h1
    have hc0 : (0 : ℝ) < (c : ℝ) ^ ((q - 1) * (1 / q)) := Real.rpow_pos_of_pos (by positivity) _
    have hexp : (1 / q - 1) = -((q - 1) * (1 / q)) := by field_simp; ring
    rw [hexp, Real.rpow_neg (by positivity), ← div_eq_inv_mul, div_le_iff₀ hc0]
    linarith [mul_comm ((c : ℝ) ^ ((q - 1) * (1 / q))) ((∑ j, a j ω ^ q) ^ (1 / q))]
  have hLint : Integrable (fun ω => (∑ j, a j ω ^ q) ^ (1 / q)) μ := by
    refine (integrable_finsetSum univ fun j _ => hint j).mono' ?_
      (Filter.Eventually.of_forall fun ω => ?_)
    · exact (Continuous.rpow_const (continuous_finset_sum _ fun j _ =>
        (hcont j).rpow_const fun _ => Or.inr hq0.le) fun _ => Or.inr (by positivity)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sum_nonneg fun j _ =>
        Real.rpow_nonneg (ha0 j ω) _) _)]
      exact hup ω
  have hmain : (c : ℝ) ^ (1 / q - 1) * ((c : ℝ) * (Real.sqrt (2 / π) * S)) ≤
      ∫ ω, (∑ j, a j ω ^ q) ^ (1 / q) ∂μ := by
    calc (c : ℝ) ^ (1 / q - 1) * ((c : ℝ) * (Real.sqrt (2 / π) * S))
        = (c : ℝ) ^ (1 / q - 1) * ∑ _j : Fin c, Real.sqrt (2 / π) * S := by simp
      _ ≤ (c : ℝ) ^ (1 / q - 1) * ∑ j, ∫ ω, a j ω ∂μ :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hcol j) (by positivity)
      _ = ∫ ω, (c : ℝ) ^ (1 / q - 1) * ∑ j, a j ω ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => hint j]
      _ ≤ _ := integral_mono ((integrable_finsetSum _ fun j _ => hint j).const_mul _) hLint hlow
  refine le_trans ?_ hmain
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hcq : (c : ℝ) ^ (1 / q - 1) * c = (c : ℝ) ^ (1 / q) := by
    rw [Real.rpow_sub_one (by positivity)]; field_simp
  have hk : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ Real.sqrt (2 / π) := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) pi_pos]
    linarith [pi_le_four]
  calc (2 : ℝ) ^ (-(1 : ℝ) / 2) * (c : ℝ) ^ (1 / q) * S
      ≤ Real.sqrt (2 / π) * (c : ℝ) ^ (1 / q) * S := by
        gcongr
    _ = (c : ℝ) ^ (1 / q - 1) * ((c : ℝ) * (Real.sqrt (2 / π) * S)) := by
        rw [← hcq]; ring
