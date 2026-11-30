-- Prove2me | solution 1 for LeastSquares.dudley_empiricalProcess
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:37.8706+00:00
-- url     : https://prove2.me/submissions/981f4450-da46-4a95-b7e5-ff2c37cc3727

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_86.hex_2d.Thm_LeastSquares_empiricalProcess_eq_innerProductProcess
import Theorems.hex_6a.hex_c0.Thm_LeastSquares_innerProductProcess_isSubGaussianProcess
import Theorems.hex_6b.hex_aa.Thm_LeastSquares_innerProductProcess_exp_integrable
import Theorems.hex_d2.hex_a6.Thm_LeastSquares_innerProductProcess_measurable
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_bd.hex_18.Thm_dudley
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (hn : 0 < n) (x : Fin n → X)
    (G : Set (X → ℝ))
    (hG_tb : TotallyBounded (empiricalMetricImage n x '' G))
    (D : ℝ) (hD : 0 < D)
    (hdiam : Metric.diam (empiricalMetricImage n x '' G) ≤ D)
    -- Base point hypotheses
    (g₀ : X → ℝ) (hg₀ : g₀ ∈ G) (hcenter : ∀ i, g₀ (x i) = 0)
    -- Entropy finiteness
    (hfinite : entropyIntegralENNReal (empiricalMetricImage n x '' G) D ≠ ⊤)
    -- Continuity in index
    (hcont : ∀ w, Continuous (fun (v : ↥(empiricalMetricImage n x '' G)) =>
      innerProductProcess n v.1 w)) :
    ∫ w, ⨆ g ∈ G, empiricalProcess n x g w ∂(stdGaussianPi n) ≤
    (12 * Real.sqrt 2) * (1 / Real.sqrt n) * entropyIntegral (empiricalMetricImage n x '' G) D := by
  -- Setup
  let μ := stdGaussianPi n
  let Gx := empiricalMetricImage n x '' G
  let Z := fun (v : EmpiricalSpace n) (w : Fin n → ℝ) => innerProductProcess n v w
  let σ := subGaussianParam n
  let v₀ := empiricalMetricImage n x g₀
  -- Key facts
  haveI : IsProbabilityMeasure μ := stdGaussianPi_isProbabilityMeasure
  have hσ : 0 < σ := by
    unfold σ subGaussianParam
    apply div_pos one_pos
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  -- Derive G.Nonempty from hg₀
  have hG_ne : G.Nonempty := ⟨g₀, hg₀⟩
  have hv₀_mem : v₀ ∈ Gx := ⟨g₀, hg₀, rfl⟩
  have hv₀_center : ∀ w, Z v₀ w = 0 := by
    intro w
    unfold Z v₀ innerProductProcess empiricalMetricImage
    simp only [hcenter, mul_zero, Finset.sum_const_zero, mul_zero]
  have hX : IsSubGaussianProcess μ Z σ := innerProductProcess_isSubGaussianProcess n hn
  have hX_meas : ∀ v, Measurable (Z v) := innerProductProcess_measurable n
  have hX_int_exp : ∀ v₁ v₂ : EmpiricalSpace n, ∀ l : ℝ,
      Integrable (fun w => Real.exp (l * (Z v₁ w - Z v₂ w))) μ :=
    innerProductProcess_exp_integrable n
  have hcont' : ∀ w, Continuous (fun (v : ↥Gx) => Z v.1 w) := hcont
  have h_sup_eq : ∀ w, (⨆ g ∈ G, empiricalProcess n x g w) =
      ⨆ v ∈ Gx, innerProductProcess n v w := fun w => by
    have h_eq : ∀ g, empiricalProcess n x g w = innerProductProcess n (empiricalMetricImage n x g) w :=
      fun g => empiricalProcess_eq_innerProductProcess n x g w
    simp_rw [h_eq]
    simp only [Gx]
    have hG_nonempty : G.Nonempty := hG_ne
    have h_bdd : BddAbove (Set.range fun (g : ↥G) => innerProductProcess n (empiricalMetricImage n x g.1) w) := by
      use Real.sqrt (∑ i, (w i)^2) * D + 1
      intro y hy
      obtain ⟨⟨g, hg⟩, rfl⟩ := hy
      unfold innerProductProcess empiricalMetricImage
      simp only
      have h_cs_upper : ∑ i : Fin n, w i * g (x i) ≤
          Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ i, (g (x i))^2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => w i) (fun i => g (x i))
      have h_cs_lower : -∑ i : Fin n, w i * g (x i) ≤
          Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ i, (g (x i))^2) := by
        have h : ∑ i : Fin n, (-w i) * g (x i) ≤
            Real.sqrt (∑ i, (-w i)^2) * Real.sqrt (∑ i, (g (x i))^2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -w i) (fun i => g (x i))
        simp only [neg_sq, neg_mul, Finset.sum_neg_distrib] at h
        exact h
      have h_cs : |∑ i, w i * g (x i)| ≤ Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ i, (g (x i))^2) :=
        abs_le.mpr ⟨by linarith, h_cs_upper⟩
      have h_mem : empiricalMetricImage n x g ∈ Gx := ⟨g, hg, rfl⟩
      have h_diam := Metric.dist_le_diam_of_mem (TotallyBounded.isBounded hG_tb) hv₀_mem h_mem
      have hv₀_zero : v₀ = 0 := by
        funext i
        simp only [v₀, empiricalMetricImage]
        exact hcenter i
      rw [hv₀_zero] at h_diam
      have h_dist_zero : dist (0 : EmpiricalSpace n) (empiricalMetricImage n x g) =
          empiricalNorm n (fun i => g (x i)) := by
        have h_dist_eq : dist (0 : EmpiricalSpace n) (empiricalMetricImage n x g) =
            empiricalNorm n ((0 : EmpiricalSpace n) - empiricalMetricImage n x g) := rfl
        rw [h_dist_eq]
        have h_sub : (0 : EmpiricalSpace n) - empiricalMetricImage n x g =
            -(empiricalMetricImage n x g) := by
          funext i
          show (0 : ℝ) - empiricalMetricImage n x g i = -(empiricalMetricImage n x g i)
          ring
        rw [h_sub]
        exact empiricalNorm_neg n (empiricalMetricImage n x g)
      rw [h_dist_zero] at h_diam
      have h_norm_bound : empiricalNorm n (fun i => g (x i)) ≤ D := le_trans h_diam hdiam
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hD_nonneg : 0 ≤ D := le_of_lt hD
      have h_sum_sq : ∑ i, (g (x i))^2 ≤ n * D^2 := by
        have h1 : empiricalNorm n (fun i => g (x i)) = Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (g (x i))^2) := rfl
        have h_norm_nonneg : 0 ≤ empiricalNorm n (fun i => g (x i)) := by
          unfold empiricalNorm
          positivity
        have h2 : (empiricalNorm n (fun i => g (x i)))^2 ≤ D^2 := by
          apply sq_le_sq'
          · linarith
          · exact h_norm_bound
        rw [h1, sq_sqrt (by positivity)] at h2
        have h3 : (n : ℝ)⁻¹ * ∑ i, (g (x i))^2 ≤ D^2 := h2
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        calc ∑ i, (g (x i))^2 = n * ((n : ℝ)⁻¹ * ∑ i, (g (x i))^2) := by field_simp
          _ ≤ n * D^2 := by apply mul_le_mul_of_nonneg_left h3 (le_of_lt hn_pos)
      have h_sqrt_sum : Real.sqrt (∑ i, (g (x i))^2) ≤ Real.sqrt n * D := by
        have h1 : Real.sqrt n * D = Real.sqrt n * Real.sqrt (D^2) := by
          rw [Real.sqrt_sq hD_nonneg]
        have h2 : Real.sqrt n * Real.sqrt (D^2) = Real.sqrt (n * D^2) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
        rw [h1, h2]
        exact Real.sqrt_le_sqrt h_sum_sq
      have hn_inv_nonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
      have hsqrt_w_nonneg : 0 ≤ Real.sqrt (∑ i, (w i)^2) := Real.sqrt_nonneg _
      have h_abs_bound : |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| ≤ Real.sqrt (∑ i, (w i)^2) * D := by
        calc |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|
            = (n : ℝ)⁻¹ * |∑ i, w i * g (x i)| := by rw [abs_mul, abs_of_nonneg hn_inv_nonneg]
          _ ≤ (n : ℝ)⁻¹ * (Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ i, (g (x i))^2)) := by
              apply mul_le_mul_of_nonneg_left h_cs hn_inv_nonneg
          _ ≤ (n : ℝ)⁻¹ * (Real.sqrt (∑ i, (w i)^2) * (Real.sqrt n * D)) := by
              apply mul_le_mul_of_nonneg_left _ hn_inv_nonneg
              apply mul_le_mul_of_nonneg_left h_sqrt_sum hsqrt_w_nonneg
          _ = Real.sqrt (∑ i, (w i)^2) * D / Real.sqrt n := by
              rw [mul_comm (Real.sqrt n) D, ← mul_assoc]
              have hsqrt_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
              have h_sqrt_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (le_of_lt hn_pos)
              field_simp
              rw [sq, h_sqrt_sq]; ring
          _ ≤ Real.sqrt (∑ i, (w i)^2) * D := by
              have h_prod_nonneg : 0 ≤ Real.sqrt (∑ i, (w i)^2) * D := by positivity
              apply div_le_self h_prod_nonneg
              have h_one_le_n : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
              exact Real.one_le_sqrt.mpr h_one_le_n
      have h_lt : (n : ℝ)⁻¹ * ∑ i, w i * g (x i) < Real.sqrt (∑ i, (w i)^2) * D + 1 :=
        calc (n : ℝ)⁻¹ * ∑ i, w i * g (x i)
            ≤ |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := le_abs_self _
          _ ≤ Real.sqrt (∑ i, (w i)^2) * D := h_abs_bound
          _ < Real.sqrt (∑ i, (w i)^2) * D + 1 := by linarith
      exact le_of_lt h_lt
    have h_ssup : sSup ∅ ≤ ⨆ (g : ↥G), innerProductProcess n (empiricalMetricImage n x g.1) w := by
      simp only [Real.sSup_empty]
      obtain ⟨g', hg'⟩ := hG_nonempty
      calc (0 : ℝ) = innerProductProcess n v₀ w := (hv₀_center w).symm
        _ ≤ ⨆ (g : ↥G), innerProductProcess n (empiricalMetricImage n x g.1) w := by
            apply le_ciSup h_bdd ⟨g₀, hg₀⟩
    haveI : Nonempty (X → ℝ) := ⟨fun _ => 0⟩
    haveI : Nonempty (EmpiricalSpace n) := ⟨0⟩
    have h_ciSup := ciSup_image (s := G) (f := empiricalMetricImage n x)
      (g := fun v => innerProductProcess n v w) h_bdd h_ssup
    exact h_ciSup.symm
  conv_lhs =>
    arg 2
    ext w
    rw [h_sup_eq w]
  have h_dudley := @dudley (Fin n → ℝ) _ (EmpiricalSpace n) _ μ _ Z σ hσ hX
    Gx hG_tb D hD hdiam v₀ hv₀_mem hv₀_center hX_meas hX_int_exp hfinite hcont'
  have hσ_eq : σ = 1 / Real.sqrt n := rfl
  rw [hσ_eq] at h_dudley
  calc ∫ w, ⨆ v ∈ Gx, Z v w ∂μ
      ≤ (12 * Real.sqrt 2) * σ * entropyIntegral Gx D := h_dudley
    _ = (12 * Real.sqrt 2) * (1 / Real.sqrt n) * entropyIntegral Gx D := by rw [hσ_eq]
end LeastSquares
