-- Prove2me | solution 1 for VSPSqrt.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T23:42:03.674932+00:00
-- url     : https://prove2.me/submissions/574accf5-23cc-43e1-a8a7-1bc4ed886e6c

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component
import Theorems.hex_51.hex_b9.Thm_VSPSqrt_lemma_5_1

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace VSPSqrt.T52Aux

variable {n : ℕ}

instance instProbGauss : IsProbabilityMeasure (gaussVec n) := by unfold gaussVec; infer_instance

/-- test directions (dense) -/
noncomputable def dvec (n : ℕ) (j : ℕ) : Vec n := TopologicalSpace.denseSeq (Vec n) (Nat.unpair j).1

/-- test thresholds: all positive rationals `(m+1)/(l+1)` -/
noncomputable def thr (j : ℕ) : ℝ :=
  ((Nat.unpair (Nat.unpair j).2).1 + 1 : ℝ) / ((Nat.unpair (Nat.unpair j).2).2 + 1 : ℝ)

/-- normalized projection of the `j`-th test vector onto `Eᗮ` (zero if the projection vanishes) -/
noncomputable def dirOf (E : Submodule ℝ (Vec n)) (j : ℕ) : Vec n :=
  ‖Eᗮ.starProjection (dvec n j)‖⁻¹ • Eᗮ.starProjection (dvec n j)

/-! ### Part A: Gaussian splitting -/

lemma proj_sup_singleton (E : Submodule ℝ (Vec n)) (u : Vec n) (hu : ‖u‖ = 1) (huE : u ∈ Eᗮ)
    (x : Vec n) :
    (E ⊔ ℝ ∙ u).starProjection x = E.starProjection x + ⟪u, x⟫ • u := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.add_mem _ (Submodule.mem_sup_left (E.starProjection_apply_mem x))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)))
  · intro w hw
    obtain ⟨e, he, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have hue : ⟪u, e⟫ = 0 := Submodule.inner_left_of_mem_orthogonal he huE
    have hPu : ⟪E.starProjection x, u⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (E.starProjection_apply_mem x) huE
    have h1 : ⟪x - E.starProjection x, e⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero x e he
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    rw [sub_add_eq_sub_sub]
    simp only [inner_add_right, inner_smul_right, inner_sub_left, inner_smul_left, hue, hPu, huu]
    rw [inner_sub_left] at h1
    rw [real_inner_comm u x]
    simp at *
    linarith

lemma pa_proj_split (E : Submodule ℝ (Vec n)) (u : Vec n) (hu : ‖u‖ = 1) (huE : u ∈ Eᗮ)
    (g : Vec n) :
    Eᗮ.starProjection g = ⟪u, g⟫ • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
    proj_sup_singleton E u hu huE]
  abel

lemma gauss_split (E : Submodule ℝ (Vec n)) (u : Vec n) (hu : ‖u‖ = 1) (huE : u ∈ Eᗮ)
    (F : Vec n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g, F (Eᗮ.starProjection g) ∂(gaussVec n) =
      ∫⁻ t, ∫⁻ g, F (t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g) ∂(gaussVec n) ∂(gaussianReal 0 1) := by
  set W' := (E ⊔ ℝ ∙ u)ᗮ with hW'
  let X : Vec n → ℝ := fun g => ⟪u, g⟫
  let Y : Vec n → Vec n := fun g => W'.starProjection g
  have hX : Measurable X := by fun_prop
  have hY : Measurable Y := W'.starProjection.continuous.measurable
  have hγ : gaussVec n = stdGaussian (Vec n) := rfl
  -- joint Gaussianity
  have hXY : HasGaussianLaw (fun g => (X g, Y g)) (gaussVec n) := by
    rw [hγ]
    have := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian (Vec n))).map_fun
      ((innerSL ℝ u).prod W'.starProjection)
    simpa [X, Y] using this
  -- uncorrelated
  have hind : IndepFun X Y (gaussVec n) := by
    apply hXY.indepFun_of_covariance_inner
    intro x y
    have hfx : (fun g : Vec n => ⟪x, X g⟫) = fun g => ⟪x • u, g⟫ := by
      funext g; simp [X, inner_smul_left, mul_comm]
    have hfy : (fun g : Vec n => ⟪y, Y g⟫) = fun g => ⟪W'.starProjection y, g⟫ := by
      funext g; simp only [Y]
      rw [Submodule.inner_starProjection_left_eq_right]
    rw [hfx, hfy, hγ, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian]
    have hmem : W'.starProjection y ∈ W' := W'.starProjection_apply_mem y
    have : u ∈ E ⊔ ℝ ∙ u := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    rw [innerSL_apply_apply, inner_smul_left, Submodule.inner_right_of_mem_orthogonal this hmem]
    simp
  -- law of X
  have hlawX : (gaussVec n).map X = gaussianReal 0 1 := by
    rw [hXY.fst.map_eq_gaussianReal]
    have h1 : ∫ g, X g ∂(gaussVec n) = 0 := by
      have := integral_strongDual_stdGaussian (E := Vec n) (innerSL ℝ u)
      simpa [X, hγ] using this
    have h2 : Var[X; gaussVec n] = 1 := by
      have := variance_dual_stdGaussian (E := Vec n) (innerSL ℝ u)
      rw [innerSL_apply_norm, hu] at this
      simpa [X, hγ] using this
    rw [h1, h2]; simp
  have hprod : (gaussVec n).map (fun g => (X g, Y g)) =
      (gaussianReal 0 1).prod ((gaussVec n).map Y) := by
    rw [← hlawX]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind
  have hsplit : ∀ g, Eᗮ.starProjection g = X g • u + Y g := fun g => pa_proj_split E u hu huE g
  have hG : Measurable fun p : ℝ × Vec n => F (p.1 • u + p.2) := by
    apply hF.comp; fun_prop
  calc ∫⁻ g, F (Eᗮ.starProjection g) ∂(gaussVec n)
      = ∫⁻ g, (fun p : ℝ × Vec n => F (p.1 • u + p.2)) (X g, Y g) ∂(gaussVec n) := by
        simp_rw [hsplit]
    _ = ∫⁻ p, F (p.1 • u + p.2) ∂((gaussVec n).map (fun g => (X g, Y g))) := by
        rw [lintegral_map hG (hX.prodMk hY)]
    _ = ∫⁻ t, ∫⁻ z, F (t • u + z) ∂((gaussVec n).map Y) ∂(gaussianReal 0 1) := by
        rw [hprod, lintegral_prod _ hG.aemeasurable]
    _ = _ := by
        congr 1; funext t
        rw [lintegral_map (f := fun z => F (t • u + z)) (hF.comp (by fun_prop)) hY]

/-! ### Part B: the one-step potential estimate -/

lemma pb_measB (x : ℝ) : MeasurableSet {t : ℝ | x ≤ |t|} :=
  measurableSet_le measurable_const continuous_abs.measurable

/-- Two-sided Chernoff bound for a centered real Gaussian. -/
lemma pb_tail (v : NNReal) (x l : ℝ) (hx : 0 ≤ x) (hl : 0 ≤ l) :
    gaussianReal 0 v {t : ℝ | x ≤ |t|} ≤
      ENNReal.ofReal (2 * Real.exp (v * l ^ 2 / 2 - l * x)) := by
  have hpt : ∀ t : ℝ, {t : ℝ | x ≤ |t|}.indicator (fun _ => (1:ℝ≥0∞)) t ≤
      ENNReal.ofReal ((Real.exp (l * t) + Real.exp (-l * t)) * Real.exp (-l * x)) := by
    intro t
    by_cases ht : x ≤ |t|
    · rw [Set.indicator_of_mem (by exact ht)]
      rw [ENNReal.one_le_ofReal]
      rcases le_total 0 t with h0 | h0
      · have : l * x ≤ l * t := mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg h0] at ht) hl
        have h1 : 1 ≤ Real.exp (l * t) * Real.exp (-l * x) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        nlinarith [Real.exp_pos (-l * t), Real.exp_pos (-l * x)]
      · have : l * x ≤ l * (-t) := mul_le_mul_of_nonneg_left (by rwa [abs_of_nonpos h0] at ht) hl
        have h1 : 1 ≤ Real.exp (-l * t) * Real.exp (-l * x) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        nlinarith [Real.exp_pos (l * t), Real.exp_pos (-l * x)]
    · rw [Set.indicator_of_notMem (by exact ht)]; exact bot_le
  calc gaussianReal 0 v {t : ℝ | x ≤ |t|}
      = ∫⁻ t, {t : ℝ | x ≤ |t|}.indicator (fun _ => (1:ℝ≥0∞)) t ∂(gaussianReal 0 v) := by
        rw [lintegral_indicator (pb_measB x), setLIntegral_const, one_mul]
    _ ≤ ∫⁻ t, ENNReal.ofReal ((Real.exp (l * t) + Real.exp (-l * t)) * Real.exp (-l * x))
          ∂(gaussianReal 0 v) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ t, (Real.exp (l * t) + Real.exp (-l * t)) * Real.exp (-l * x)
          ∂(gaussianReal 0 v)) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact ((integrable_exp_mul_gaussianReal l).add
            (integrable_exp_mul_gaussianReal (-l))).mul_const _
        · exact Filter.Eventually.of_forall (fun t => by positivity)
    _ = _ := by
        congr 1
        rw [integral_mul_const, integral_add (integrable_exp_mul_gaussianReal l)
          (integrable_exp_mul_gaussianReal (-l))]
        have h1 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) l
        have h2 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) (-l)
        simp only [mgf] at h1 h2
        rw [h1, h2]
        rw [show Real.exp (v * l ^ 2 / 2 - l * x) = Real.exp (v * l ^ 2 / 2) * Real.exp (-l * x) by
          rw [← Real.exp_add]; ring_nf]
        ring_nf

lemma pb_pdf (t : ℝ) :
    gaussianPDFReal 0 1 t * Real.exp (t ^ 2 / 4) = Real.sqrt 2 * gaussianPDFReal 0 2 t := by
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, mul_one, sub_zero]
  have h : Real.sqrt (2 * Real.pi * 2) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.pi * 2 = 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num)]
  rw [h]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (2 * Real.pi))⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    field_simp
  rw [← mul_assoc, h3, mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma pb_I (x : ℝ) (hx : 0 ≤ x) :
    ∫⁻ t in {t : ℝ | x ≤ |t|}, ENNReal.ofReal (Real.exp (t ^ 2 / 4)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-x ^ 2 / 4)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)
      (pb_measB x)]
  have : ∀ t, (gaussianPDF 0 1 * fun t => ENNReal.ofReal (Real.exp (t ^ 2 / 4))) t =
      ENNReal.ofReal (Real.sqrt 2) * gaussianPDF 0 2 t := by
    intro t
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (by unfold gaussianPDFReal; positivity),
      ← ENNReal.ofReal_mul (by positivity), pb_pdf]
  simp_rw [this]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), ← gaussianReal_apply _ two_ne_zero]
  calc ENNReal.ofReal (Real.sqrt 2) * gaussianReal 0 2 {t : ℝ | x ≤ |t|}
      ≤ ENNReal.ofReal (Real.sqrt 2) *
          ENNReal.ofReal (2 * Real.exp (((2 : NNReal) : ℝ) * (x / 2) ^ 2 / 2 - x / 2 * x)) := by
        gcongr; exact pb_tail 2 x (x / 2) hx (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show ((2 : NNReal) : ℝ) * (x / 2) ^ 2 / 2 - x / 2 * x = -x ^ 2 / 4 by
          push_cast; ring]
        ring

lemma pb_sqrt_form (σ R q : ℝ) (hq : 0 ≤ q) :
    q * Real.exp ((σ - Real.log q) / 2 + R) ≤ Real.exp (σ / 2 + R) * Real.sqrt q := by
  rcases hq.eq_or_lt with rfl | hq'
  · simp
  · have hs : Real.sqrt q = Real.exp (Real.log q / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq']; ring_nf
    rw [hs]
    refine le_of_eq ?_
    calc q * Real.exp ((σ - Real.log q) / 2 + R)
        = Real.exp (Real.log q) * Real.exp ((σ - Real.log q) / 2 + R) := by
          rw [Real.exp_log hq']
      _ = Real.exp (σ / 2 + R) * Real.exp (Real.log q / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma pb_amgm (a b : ℝ) : b * a ≤ 1 / 5 * a ^ 2 + 5 / 4 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 5 / 2 * b)]

lemma pot_step (σ R x q : ℝ) (f : ℝ → ℝ) (hR : 0 ≤ R) (hx : 0 < x) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (hfle : ∀ t, f t ≤ Real.exp σ) (hq : 0 ≤ q)
    (hsum : ENNReal.ofReal q +
      ∫⁻ t in {t : ℝ | x ≤ |t|}, ENNReal.ofReal (f t) ∂(gaussianReal 0 1) = 1)
    (hviol : ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6)) <
      ∫⁻ t in {t : ℝ | x ≤ |t|}, ENNReal.ofReal (f t) ∂(gaussianReal 0 1)) :
    ENNReal.ofReal (q * Real.exp ((σ - Real.log q) / 2 + R)) +
      ∫⁻ t in {t : ℝ | x ≤ |t|},
        ENNReal.ofReal (f t * Real.exp ((σ - Real.log (f t)) / 2 + R + (t ^ 2 + 1) / 8))
          ∂(gaussianReal 0 1) + ENNReal.ofReal (1 / 20) ≤
      ENNReal.ofReal (Real.exp (σ / 2 + R)) := by
  set B := {t : ℝ | x ≤ |t|} with hBdef
  have hB : MeasurableSet B := pb_measB x
  set P := ∫⁻ t in B, ENNReal.ofReal (f t) ∂(gaussianReal 0 1) with hPdef
  have hPle : P ≤ 1 := by rw [← hsum]; exact le_add_self
  have hPtop : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hPle
  set p := P.toReal with hpdef
  have hPp : P = ENNReal.ofReal p := (ENNReal.ofReal_toReal hPtop).symm
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hqp : q + p = 1 := by
    have h1 : ENNReal.ofReal (q + p) = 1 := by rw [ENNReal.ofReal_add hq hp0, ← hPp, hsum]
    have := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
  have hp1 : p ≤ 1 := by linarith
  have hviol' : Real.exp (2 - x ^ 2 / 6) < p := by
    rw [hPp] at hviol
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).1 hviol
  have hppos : 0 < p := lt_trans (Real.exp_pos _) hviol'
  -- p ≤ e^σ γ(B)
  have hpσ : p ≤ Real.exp σ * (2 * Real.exp (-x ^ 2 / 2)) := by
    have h1 : P ≤ ENNReal.ofReal (Real.exp σ) * gaussianReal 0 1 B := by
      calc P ≤ ∫⁻ t in B, ENNReal.ofReal (Real.exp σ) ∂(gaussianReal 0 1) :=
            lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hfle t))
        _ = _ := by rw [setLIntegral_const]
    have h2 : gaussianReal 0 1 B ≤ ENNReal.ofReal (2 * Real.exp (-x ^ 2 / 2)) := by
      have := pb_tail 1 x x hx.le hx.le
      rw [show ((1 : NNReal) : ℝ) * x ^ 2 / 2 - x * x = -x ^ 2 / 2 by push_cast; ring] at this
      exact this
    have h3 : ENNReal.ofReal p ≤ ENNReal.ofReal (Real.exp σ * (2 * Real.exp (-x ^ 2 / 2))) := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hPp]; exact h1.trans (by gcongr)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  set K := Real.exp (σ / 2 + R) with hKdef
  have hK0 : 0 < K := Real.exp_pos _
  -- K p ≥ 1
  have hKp : 1 ≤ K * p := by
    have hK : Real.exp (σ / 2) ≤ K := Real.exp_le_exp.2 (by linarith)
    have hcube : Real.exp (6 - x ^ 2 / 2) < p ^ 3 := by
      have : Real.exp (6 - x ^ 2 / 2) = Real.exp (2 - x ^ 2 / 6) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [this]; exact pow_lt_pow_left₀ hviol' (Real.exp_pos _).le (by norm_num)
    have h1 : p * Real.exp (x ^ 2 / 2) ≤ 2 * Real.exp σ := by
      have := mul_le_mul_of_nonneg_right hpσ (Real.exp_pos (x ^ 2 / 2)).le
      calc p * Real.exp (x ^ 2 / 2) ≤ Real.exp σ * (2 * Real.exp (-x ^ 2 / 2)) *
            Real.exp (x ^ 2 / 2) := this
        _ = 2 * Real.exp σ * Real.exp (-x ^ 2 / 2 + x ^ 2 / 2) := by rw [Real.exp_add]; ring
        _ = 2 * Real.exp σ := by rw [show -x ^ 2 / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
    have h6 : 2 ≤ Real.exp 6 := by have := Real.add_one_le_exp 6; linarith
    have e6 : Real.exp 6 = Real.exp (6 - x ^ 2 / 2) * Real.exp (x ^ 2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    have a1 : p ^ 2 * (p * Real.exp (x ^ 2 / 2)) ≤ p ^ 2 * (2 * Real.exp σ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have a2 : Real.exp (6 - x ^ 2 / 2) * Real.exp (x ^ 2 / 2) < p ^ 3 * Real.exp (x ^ 2 / 2) :=
      mul_lt_mul_of_pos_right hcube (Real.exp_pos _)
    have a3 : p ^ 3 * Real.exp (x ^ 2 / 2) = p ^ 2 * (p * Real.exp (x ^ 2 / 2)) := by ring
    have hsq : 1 ≤ Real.exp σ * p ^ 2 := by nlinarith
    have hes : Real.exp σ = Real.exp (σ / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h7 : 1 ≤ Real.exp (σ / 2) * p := by
      by_contra hc
      push Not at hc
      have h0 : 0 ≤ Real.exp (σ / 2) * p := by positivity
      have : (Real.exp (σ / 2) * p) ^ 2 < 1 := by nlinarith
      rw [hes] at hsq; nlinarith
    nlinarith
  -- decay
  have hp1' : Real.exp (2 - x ^ 2 / 6) < 1 := lt_of_lt_of_le hviol' hp1
  have hx12 : 12 < x ^ 2 := by
    have := Real.exp_lt_one_iff.1 hp1'
    linarith
  have hdec : Real.exp (-x ^ 2 / 4) ≤ p * Real.exp (-3) := by
    have : Real.exp (-x ^ 2 / 4) = Real.exp (2 - x ^ 2 / 6) * Real.exp (-2 - x ^ 2 / 12) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    exact mul_le_mul hviol'.le (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hp0
  -- numerics
  have he18 : Real.exp (1 / 8) ≤ 8 / 7 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 8) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have he3 : Real.exp (-3) ≤ 1 / 20 := by
    have h1 := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : 20 ≤ Real.exp 3 := by
      rw [h3]
      have := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (3:ℕ) ≠ 0)
      norm_num at this ⊢; linarith
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hs2 : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  -- T1
  have hT1 : ENNReal.ofReal (q * Real.exp ((σ - Real.log q) / 2 + R)) ≤
      ENNReal.ofReal (K * (1 - p / 2)) := by
    apply ENNReal.ofReal_le_ofReal
    refine (pb_sqrt_form σ R q hq).trans ?_
    apply mul_le_mul_of_nonneg_left _ hK0.le
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  -- T2
  set C1 := K * Real.exp (1 / 8) * (1 / 5) with hC1
  set C2 := K * Real.exp (1 / 8) * (5 / 4) with hC2
  have hpt : ∀ t, ENNReal.ofReal
      (f t * Real.exp ((σ - Real.log (f t)) / 2 + R + (t ^ 2 + 1) / 8)) ≤
      ENNReal.ofReal C1 * ENNReal.ofReal (f t) +
        ENNReal.ofReal C2 * ENNReal.ofReal (Real.exp (t ^ 2 / 4)) := by
    intro t
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by have := hf0 t; positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := pb_sqrt_form σ (R + (t ^ 2 + 1) / 8) (f t) (hf0 t)
    have e1 : Real.exp (σ / 2 + (R + (t ^ 2 + 1) / 8)) =
        K * Real.exp (1 / 8) * Real.exp (t ^ 2 / 8) := by
      rw [hKdef, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : (σ - Real.log (f t)) / 2 + R + (t ^ 2 + 1) / 8 =
        (σ - Real.log (f t)) / 2 + (R + (t ^ 2 + 1) / 8) := by ring
    rw [e2]; refine h1.trans ?_
    rw [e1]
    have amgm := pb_amgm (Real.sqrt (f t)) (Real.exp (t ^ 2 / 8))
    rw [Real.sq_sqrt (hf0 t), ← Real.exp_nat_mul] at amgm
    rw [show ((2 : ℕ) : ℝ) * (t ^ 2 / 8) = t ^ 2 / 4 by push_cast; ring] at amgm
    have hKe : 0 ≤ K * Real.exp (1 / 8) := by positivity
    calc K * Real.exp (1 / 8) * Real.exp (t ^ 2 / 8) * Real.sqrt (f t)
        = (K * Real.exp (1 / 8)) * (Real.exp (t ^ 2 / 8) * Real.sqrt (f t)) := by ring
      _ ≤ (K * Real.exp (1 / 8)) * (1 / 5 * f t + 5 / 4 * Real.exp (t ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left amgm hKe
      _ = _ := by rw [hC1, hC2]; ring
  have hT2 : ∫⁻ t in B,
        ENNReal.ofReal (f t * Real.exp ((σ - Real.log (f t)) / 2 + R + (t ^ 2 + 1) / 8))
          ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal C1 * ENNReal.ofReal p +
        ENNReal.ofReal C2 * ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-x ^ 2 / 4)) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop), ← hPdef, hPp]
    gcongr
    exact pb_I x hx.le
  -- combine
  have hfin : K * (1 - p / 2) + C1 * p + C2 * (2 * Real.sqrt 2 * Real.exp (-x ^ 2 / 4)) + 1 / 20
      ≤ K := by
    have hE8 : 0 < Real.exp (1 / 8) := Real.exp_pos _
    have hS : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hE3 : 0 < Real.exp (-3) := Real.exp_pos _
    have m0 : 5 / 2 * Real.sqrt 2 * Real.exp (-3) ≤ 5 / 2 * 1.415 * (1 / 20) := by
      apply mul_le_mul _ he3 hE3.le (by norm_num)
      linarith
    have m1 : Real.exp (1 / 8) * (1 / 5 + 5 / 2 * Real.sqrt 2 * Real.exp (-3)) ≤ 0.431 := by
      calc Real.exp (1 / 8) * (1 / 5 + 5 / 2 * Real.sqrt 2 * Real.exp (-3))
          ≤ 8 / 7 * (1 / 5 + 5 / 2 * 1.415 * (1 / 20)) :=
            mul_le_mul he18 (by linarith) (by positivity) (by norm_num)
        _ ≤ 0.431 := by norm_num
    have m2 : C2 * (2 * Real.sqrt 2 * Real.exp (-x ^ 2 / 4)) ≤
        K * p * (Real.exp (1 / 8) * (5 / 2 * Real.sqrt 2 * Real.exp (-3))) := by
      have : 0 ≤ K * Real.exp (1 / 8) * (5 / 2) * Real.sqrt 2 := by positivity
      calc C2 * (2 * Real.sqrt 2 * Real.exp (-x ^ 2 / 4))
          = K * Real.exp (1 / 8) * (5 / 2) * Real.sqrt 2 * Real.exp (-x ^ 2 / 4) := by
            rw [hC2]; ring
        _ ≤ K * Real.exp (1 / 8) * (5 / 2) * Real.sqrt 2 * (p * Real.exp (-3)) :=
            mul_le_mul_of_nonneg_left hdec this
        _ = _ := by ring
    have m3 : K * p * (Real.exp (1 / 8) * (1 / 5 + 5 / 2 * Real.sqrt 2 * Real.exp (-3))) ≤
        K * p * 0.431 := mul_le_mul_of_nonneg_left m1 (by positivity)
    have e : C1 * p = K * p * (Real.exp (1 / 8) * (1 / 5)) := by rw [hC1]; ring
    nlinarith
  calc ENNReal.ofReal (q * Real.exp ((σ - Real.log q) / 2 + R)) +
      ∫⁻ t in B,
        ENNReal.ofReal (f t * Real.exp ((σ - Real.log (f t)) / 2 + R + (t ^ 2 + 1) / 8))
          ∂(gaussianReal 0 1) + ENNReal.ofReal (1 / 20)
      ≤ ENNReal.ofReal (K * (1 - p / 2)) + (ENNReal.ofReal C1 * ENNReal.ofReal p +
        ENNReal.ofReal C2 * ENNReal.ofReal (2 * Real.sqrt 2 * Real.exp (-x ^ 2 / 4))) +
          ENNReal.ofReal (1 / 20) := by gcongr
    _ = ENNReal.ofReal (K * (1 - p / 2) + C1 * p +
          C2 * (2 * Real.sqrt 2 * Real.exp (-x ^ 2 / 4)) + 1 / 20) := by
        have hC1n : 0 ≤ C1 := by positivity
        have hC2n : 0 ≤ C2 := by positivity
        have h12 : 0 ≤ K * (1 - p / 2) := mul_nonneg hK0.le (by linarith)
        rw [← ENNReal.ofReal_mul hC1n, ← ENNReal.ofReal_mul hC2n,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add h12 (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        congr 1; ring
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hfin


/-! ### Part C: cost bounds from the exponential moment -/

lemma pc_rpow_le (z u : ℝ) (hz : 0 ≤ z) (hu : 0 < u) :
    z ^ u ≤ u ^ u * Real.exp (z - u) := by
  have h1 : z ≤ u * Real.exp (z / u - 1) := by
    have h0 := Real.add_one_le_exp (z / u - 1)
    have h2 : z / u ≤ Real.exp (z / u - 1) := by linarith
    calc z = u * (z / u) := by field_simp
      _ ≤ u * Real.exp (z / u - 1) := by gcongr
  calc z ^ u ≤ (u * Real.exp (z / u - 1)) ^ u := Real.rpow_le_rpow hz h1 hu.le
    _ = u ^ u * Real.exp (z / u - 1) ^ u := Real.mul_rpow hu.le (Real.exp_pos _).le
    _ = u ^ u * Real.exp (z - u) := by
        rw [← Real.exp_mul]; congr 2; field_simp

lemma cost_bounds {Ω : Type} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    (c : Ω → ℝ) (hc : Measurable c) (hc0 : ∀ ω, 0 ≤ c ω) (a : ℝ) (ha : 0 ≤ a)
    (hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (c ω / 8)) ∂π ≤ ENNReal.ofReal (Real.exp (a / 2))) :
    (∀ t : ℝ, 0 ≤ t → π {ω | 4 * a + 8 * t < c ω} ≤ ENNReal.ofReal (Real.exp (-t))) ∧
    ∀ u : ℝ, 1 ≤ u → eLpNorm c (ENNReal.ofReal u) π ≤ ENNReal.ofReal (4 * a + 8 * u) := by
  refine ⟨fun t ht => ?_, fun u hu => ?_⟩
  · set ε := ENNReal.ofReal (Real.exp (a / 2 + t)) with hε
    have hsub : {ω | 4 * a + 8 * t < c ω} ⊆
        {ω | ε ≤ ENNReal.ofReal (Real.exp (c ω / 8))} := by
      intro ω hω
      have hω' : 4 * a + 8 * t < c ω := hω
      show ε ≤ ENNReal.ofReal (Real.exp (c ω / 8))
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith
    have hmk := mul_meas_ge_le_lintegral₀ (μ := π)
      (f := fun ω => ENNReal.ofReal (Real.exp (c ω / 8))) (by fun_prop) ε
    have hε0 : ε ≠ 0 := by simp [ε, Real.exp_pos]
    have hεt : ε ≠ ⊤ := ENNReal.ofReal_ne_top
    calc π {ω | 4 * a + 8 * t < c ω} ≤ π {ω | ε ≤ ENNReal.ofReal (Real.exp (c ω / 8))} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal (Real.exp (a / 2)) / ε := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl hεt), mul_comm]
          exact hmk.trans hexp
      _ = ENNReal.ofReal (Real.exp (-t)) := by
          rw [hε, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
          congr 1
          rw [← Real.exp_sub]; congr 1; ring
  · have hu0 : 0 < u := by linarith
    set Z : Ω → ℝ := fun ω => max (c ω - 4 * a) 0 / 8 with hZdef
    have hZm : Measurable Z := ((hc.sub_const _).max measurable_const).div_const 8
    have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => by
      simp only [Z]; exact div_nonneg (le_max_right _ _) (by norm_num)
    have hcle : ∀ ω, c ω ≤ 4 * a + 8 * Z ω := fun ω => by
      simp only [Z]; have := le_max_left (c ω - 4 * a) 0; linarith
    have hexpZ : ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω)) ∂π ≤ 2 := by
      have hpt : ∀ ω, ENNReal.ofReal (Real.exp (Z ω)) ≤
          1 + ENNReal.ofReal (Real.exp (-(a / 2))) * ENNReal.ofReal (Real.exp (c ω / 8)) := by
        intro ω
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total (c ω - 4 * a) 0 with h | h
        · have : Z ω = 0 := by simp [Z, max_eq_right h]
          rw [this, Real.exp_zero]; linarith [Real.exp_pos (-(a / 2) + c ω / 8)]
        · have : Z ω = -(a / 2) + c ω / 8 := by simp only [Z, max_eq_left h]; ring
          rw [this]; linarith
      calc _ ≤ ∫⁻ ω, (1 + ENNReal.ofReal (Real.exp (-(a / 2))) *
              ENNReal.ofReal (Real.exp (c ω / 8))) ∂π := lintegral_mono hpt
        _ = 1 + ENNReal.ofReal (Real.exp (-(a / 2))) *
              ∫⁻ ω, ENNReal.ofReal (Real.exp (c ω / 8)) ∂π := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ (by fun_prop)]
        _ ≤ 1 + ENNReal.ofReal (Real.exp (-(a / 2))) * ENNReal.ofReal (Real.exp (a / 2)) := by
            gcongr
        _ = 2 := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
              Real.exp_zero, ENNReal.ofReal_one, one_add_one_eq_two]
    have hZu : eLpNorm Z (ENNReal.ofReal u) π ≤ ENNReal.ofReal u := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hu0.le]
      have hint : ∫⁻ ω, ‖Z ω‖ₑ ^ u ∂π ≤ ENNReal.ofReal (u ^ u) := by
        calc ∫⁻ ω, ‖Z ω‖ₑ ^ u ∂π ≤ ∫⁻ ω, ENNReal.ofReal (u ^ u * Real.exp (-u)) *
              ENNReal.ofReal (Real.exp (Z ω)) ∂π := by
              apply lintegral_mono; intro ω
              show ‖Z ω‖ₑ ^ u ≤ ENNReal.ofReal (u ^ u * Real.exp (-u)) *
                ENNReal.ofReal (Real.exp (Z ω))
              rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hZ0 ω),
                ENNReal.ofReal_rpow_of_nonneg (hZ0 ω) hu0.le,
                ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              calc Z ω ^ u ≤ u ^ u * Real.exp (Z ω - u) := pc_rpow_le _ _ (hZ0 ω) hu0
                _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ = ENNReal.ofReal (u ^ u * Real.exp (-u)) *
              ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω)) ∂π := lintegral_const_mul _ (by fun_prop)
          _ ≤ ENNReal.ofReal (u ^ u * Real.exp (-u)) * 2 := by gcongr
          _ = ENNReal.ofReal (u ^ u * Real.exp (-u) * 2) := by
              rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ u ^ u * Real.exp (-u) by positivity),
                ENNReal.ofReal_ofNat]
          _ ≤ ENNReal.ofReal (u ^ u) := by
              apply ENNReal.ofReal_le_ofReal
              have h2 : Real.exp (-u) * 2 ≤ 1 := by
                have h3 : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.mpr hu
                have he : 2 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
                rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
              have : 0 ≤ u ^ u := by positivity
              nlinarith
      calc (∫⁻ ω, ‖Z ω‖ₑ ^ u ∂π) ^ (1 / u) ≤ (ENNReal.ofReal (u ^ u)) ^ (1 / u) :=
            ENNReal.rpow_le_rpow hint (by positivity)
        _ = ENNReal.ofReal u := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← Real.rpow_mul hu0.le, mul_one_div_cancel hu0.ne', Real.rpow_one]
    have hu1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hu
    have h8 : (fun ω => 8 * Z ω) = (8 : ℝ) • Z := rfl
    calc eLpNorm c (ENNReal.ofReal u) π
        ≤ eLpNorm (fun ω => 4 * a + 8 * Z ω) (ENNReal.ofReal u) π := by
          apply eLpNorm_mono_real
          intro ω; rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hcle ω
      _ ≤ eLpNorm (fun _ => 4 * a) (ENNReal.ofReal u) π +
            eLpNorm (fun ω => 8 * Z ω) (ENNReal.ofReal u) π :=
          eLpNorm_add_le aestronglyMeasurable_const (hZm.const_mul 8).aestronglyMeasurable hu1
      _ ≤ ENNReal.ofReal (4 * a) + ENNReal.ofReal 8 * ENNReal.ofReal u := by
          gcongr
          · rw [eLpNorm_const _ (by simp; linarith) (IsProbabilityMeasure.ne_zero π), measure_univ,
              ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by linarith)]
          · rw [h8, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num)]
            gcongr
      _ = ENNReal.ofReal (4 * a + 8 * u) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith)
            (by positivity)]

/-! ### Part D: countably many tail tests suffice -/

lemma pd_tendsto_dir (E : Submodule ℝ (Vec n)) (w : Vec n) (hw : ‖w‖ = 1) (hwE : w ∈ Eᗮ) :
    ∃ i : ℕ → ℕ, ∀ m l : ℕ,
      Tendsto (fun k => dirOf E (Nat.pair (i k) (Nat.pair m l))) atTop (𝓝 w) := by
  have hd := TopologicalSpace.denseRange_denseSeq (Vec n)
  have : ∀ k : ℕ, ∃ i, dist w (TopologicalSpace.denseSeq (Vec n) i) < 1 / ((k : ℝ) + 1) :=
    fun k => Metric.denseRange_iff.mp hd w _ (by positivity)
  choose i hi using this
  refine ⟨i, fun m l => ?_⟩
  have hseq : Tendsto (fun k => TopologicalSpace.denseSeq (Vec n) (i k)) atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]; exact (hi k).le
  have hP : Tendsto (fun k => Eᗮ.starProjection (TopologicalSpace.denseSeq (Vec n) (i k)))
      atTop (𝓝 w) := by
    have := (Eᗮ.starProjection.continuous.tendsto w).comp hseq
    rwa [Submodule.starProjection_eq_self_iff.mpr hwE] at this
  have hN : Tendsto (fun k => ‖Eᗮ.starProjection (TopologicalSpace.denseSeq (Vec n) (i k))‖⁻¹)
      atTop (𝓝 1) := by
    have := hP.norm.inv₀ (by rw [hw]; norm_num)
    rwa [hw, inv_one] at this
  have := hN.smul hP
  rw [one_smul] at this
  refine this.congr (fun k => ?_)
  simp [dirOf, dvec, Nat.unpair_pair]

lemma pd_unit (E : Submodule ℝ (Vec n)) (P : Measure (Vec n))
    (h : ∀ j, P {z | thr j ≤ |⟪dirOf E j, z⟫|} ≤ ENNReal.ofReal (Real.exp (2 - thr j ^ 2 / 6)))
    (w : Vec n) (hw : ‖w‖ = 1) (hwE : w ∈ Eᗮ) (x : ℝ) (hx : 0 < x) :
    P {z | x ≤ |⟪w, z⟫|} ≤ ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6)) := by
  obtain ⟨i, hi⟩ := pd_tendsto_dir E w hw hwE
  have key : ∀ m l : ℕ, ((m : ℝ) + 1) / ((l : ℝ) + 1) < x →
      P {z | x ≤ |⟪w, z⟫|} ≤
        ENNReal.ofReal (Real.exp (2 - (((m : ℝ) + 1) / ((l : ℝ) + 1)) ^ 2 / 6)) := by
    intro m l hq
    set q : ℝ := ((m : ℝ) + 1) / ((l : ℝ) + 1) with hqdef
    have hthr : ∀ k, thr (Nat.pair (i k) (Nat.pair m l)) = q := fun k => by
      simp [thr, Nat.unpair_pair, q]
    set A : ℕ → Set (Vec n) := fun k =>
      {z | thr (Nat.pair (i k) (Nat.pair m l)) ≤ |⟪dirOf E (Nat.pair (i k) (Nat.pair m l)), z⟫|}
    set B : ℕ → Set (Vec n) := fun K => ⋂ k, ⋂ (_ : K ≤ k), A k
    have hBmono : Monotone B := by
      intro K K' hKK' z hz
      simp only [B, Set.mem_iInter] at hz ⊢
      intro k hk; exact hz k (le_trans hKK' hk)
    have hsub : {z | x ≤ |⟪w, z⟫|} ⊆ ⋃ K, B K := by
      intro z hz
      have hz' : x ≤ |⟪w, z⟫| := hz
      have ht : Tendsto (fun k => |⟪dirOf E (Nat.pair (i k) (Nat.pair m l)), z⟫|) atTop
          (𝓝 |⟪w, z⟫|) :=
        ((hi m l).inner tendsto_const_nhds).abs
      have hev := ht.eventually (lt_mem_nhds (show q < |⟪w, z⟫| by linarith))
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev
      simp only [Set.mem_iUnion]
      refine ⟨K, ?_⟩
      simp only [B, A, Set.mem_iInter, Set.mem_ofPred_eq]
      intro k hk; rw [hthr]; exact (hK k hk).le
    have hlim := tendsto_measure_iUnion_atTop (μ := P) hBmono
    calc P {z | x ≤ |⟪w, z⟫|} ≤ P (⋃ K, B K) := measure_mono hsub
      _ ≤ ENNReal.ofReal (Real.exp (2 - q ^ 2 / 6)) := by
        refine le_of_tendsto' hlim (fun K => ?_)
        have hBA : B K ⊆ A K := by
          intro z hz; simp only [B, Set.mem_iInter] at hz; exact hz K le_rfl
        calc (P ∘ B) K ≤ P (A K) := measure_mono hBA
          _ ≤ _ := by
            have := h (Nat.pair (i K) (Nat.pair m l))
            show P {z | thr (Nat.pair (i K) (Nat.pair m l)) ≤
              |⟪dirOf E (Nat.pair (i K) (Nat.pair m l)), z⟫|} ≤ _
            rw [hthr] at this ⊢; exact this
  have key2 : ∀ r : ℝ, 0 < r → r < x →
      P {z | x ≤ |⟪w, z⟫|} ≤ ENNReal.ofReal (Real.exp (2 - r ^ 2 / 6)) := by
    intro r hr hrx
    obtain ⟨q, hrq, hqx⟩ := exists_rat_btwn hrx
    have hq0 : (0 : ℝ) < q := hr.trans hrq
    have hnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq0)
    set m := q.num.toNat - 1
    set l := q.den - 1
    have hm : ((m : ℝ) + 1) = (q.num : ℝ) := by
      have h1 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
      have h2 : 1 ≤ q.num.toNat := by omega
      have h3 : (m + 1 : ℕ) = q.num.toNat := by omega
      calc ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        _ = ((q.num.toNat : ℤ) : ℝ) := by rw [h3]; rfl
        _ = q.num := by rw [h1]
    have hl : ((l : ℝ) + 1) = (q.den : ℝ) := by
      have h3 : (l + 1 : ℕ) = q.den := by have := q.den_pos; omega
      calc ((l : ℝ) + 1) = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
        _ = q.den := by rw [h3]
    have hqeq : ((m : ℝ) + 1) / ((l : ℝ) + 1) = (q : ℝ) := by rw [hm, hl, Rat.cast_def]
    refine (key m l (by rw [hqeq]; exact hqx)).trans ?_
    rw [hqeq]
    apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
    have : r ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
    linarith
  have hc : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (2 - r ^ 2 / 6))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hcont := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Set.Iio x))
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hx] with r hr using key2 r hr.1 hr.2

lemma sg_of_tests (E : Submodule ℝ (Vec n)) (P : Measure (Vec n)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ z ∂P, z ∈ Eᗮ)
    (h : ∀ j, P {z | thr j ≤ |⟪dirOf E j, z⟫|} ≤ ENNReal.ofReal (Real.exp (2 - thr j ^ 2 / 6))) :
    IsSG P 5 := by
  apply VSPSqrt.lemma_5_1 n P
  intro v hv x hx
  have hnull : P {z | ¬ z ∈ Eᗮ} = 0 := ae_iff.mp hP
  set w := Eᗮ.starProjection v with hwdef
  have hinner : ∀ z ∈ Eᗮ, ⟪v, z⟫ = ⟪w, z⟫ := by
    intro z hz
    rw [hwdef, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hz]
  have hwle : ‖w‖ ≤ 1 := by rw [← hv]; exact Submodule.norm_starProjection_apply_le _ v
  by_cases hw0 : w = 0
  · have hsub : {Y : Vec n | x ≤ |inner ℝ v Y|} ⊆ {z | ¬ z ∈ Eᗮ} := by
      intro z hz hzE
      have hz' : x ≤ |⟪v, z⟫| := hz
      rw [hinner z hzE, hw0, inner_zero_left, abs_zero] at hz'
      linarith
    calc P {Y : Vec n | x ≤ |inner ℝ v Y|} ≤ P {z | ¬ z ∈ Eᗮ} := measure_mono hsub
      _ = 0 := hnull
      _ ≤ _ := by simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set wh := ‖w‖⁻¹ • w with hwh
    have hwh1 : ‖wh‖ = 1 := norm_smul_inv_norm hw0
    have hwhE : wh ∈ Eᗮ := Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
    have hsub : {Y : Vec n | x ≤ |inner ℝ v Y|} ⊆ {z | x ≤ |⟪wh, z⟫|} ∪ {z | ¬ z ∈ Eᗮ} := by
      intro z hz
      by_cases hzE : z ∈ Eᗮ
      · left
        have hz' : x ≤ |⟪v, z⟫| := hz
        show x ≤ |⟪wh, z⟫|
        rw [hinner z hzE] at hz'
        have hww : w = ‖w‖ • wh := by
          rw [hwh, smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
        rw [hww, inner_smul_left, abs_mul] at hz'
        simp only [conj_trivial, abs_norm] at hz'
        have : ‖w‖ * |⟪wh, z⟫| ≤ |⟪wh, z⟫| :=
          mul_le_of_le_one_left (abs_nonneg _) hwle
        linarith
      · right; exact hzE
    calc P {Y : Vec n | x ≤ |inner ℝ v Y|}
        ≤ P ({z | x ≤ |⟪wh, z⟫|} ∪ {z | ¬ z ∈ Eᗮ}) := measure_mono hsub
      _ ≤ P {z | x ≤ |⟪wh, z⟫|} + P {z | ¬ z ∈ Eᗮ} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6)) + 0 := by
          rw [hnull]; gcongr; exact pd_unit E P h wh hwh1 hwhE x hx
      _ = _ := add_zero _


/-! ### The splitting process -/

/-- countable piecewise measurability -/
lemma meas_piece {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    (s : α → ι) (hs : ∀ i, MeasurableSet {a | s a = i}) (F : ι → α → β)
    (hF : ∀ i, Measurable (F i)) : Measurable (fun a => F (s a) a) := by
  intro T hT
  have : (fun a => F (s a) a) ⁻¹' T = ⋃ i, {a | s a = i} ∩ (F i) ⁻¹' T := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨s a, rfl, h⟩, fun ⟨i, hi, h⟩ => hi ▸ h⟩
  rw [this]
  exact MeasurableSet.iUnion fun i => (hs i).inter (hF i hT)

abbrev Hist := List (ℕ × Bool)

/-- the flat of a history -/
noncomputable def hE : Hist → Submodule ℝ (Vec n)
  | [] => ⊥
  | (j, b) :: h => if b then hE h ⊔ ℝ ∙ dirOf (hE h) j else hE h

/-- the cut of a history -/
def hC : Hist → Set (Vec n)
  | [] => Set.univ
  | (j, b) :: h => if b then hC h else hC h ∩ {w | |⟪dirOf (hE h) j, w⟫| < thr j}

section process
variable (ρt : Vec n → ℝ)

noncomputable def psi (h : Hist) (w : Vec n) : ℝ := (hC h).indicator ρt w

noncomputable def Zl (h : Hist) (y : Vec n) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (psi ρt h (y + (hE h)ᗮ.starProjection g)) ∂(gaussVec n)

noncomputable def Zr (h : Hist) (y : Vec n) : ℝ := (Zl ρt h y).toReal

noncomputable def phi (h : Hist) (y : Vec n) : Vec n → ℝ := fun z => psi ρt h (y + z) / Zr ρt h y

noncomputable def bulk (h : Hist) (y : Vec n) : Measure (Vec n) := bulkLawOn (hE h)ᗮ (phi ρt h y)

noncomputable def law (h : Hist) (y : Vec n) : Measure (Vec n) := componentLaw (hE h) y (phi ρt h y)

def viol (h : Hist) (y : Vec n) (j : ℕ) : Prop :=
  ENNReal.ofReal (Real.exp (2 - thr j ^ 2 / 6)) < bulk ρt h y {z | thr j ≤ |⟪dirOf (hE h) j, z⟫|}

open Classical in
noncomputable def step (h : Hist) (ω : Vec n) : Hist :=
  if hv : ∃ j, viol ρt h ((hE h).starProjection ω) j then
    (Nat.find hv, decide (thr (Nat.find hv) ≤ |⟪dirOf (hE h) (Nat.find hv), ω⟫|)) :: h
  else h

noncomputable def hist : ℕ → Vec n → Hist
  | 0, _ => []
  | k + 1, ω => step ρt (hist k ω) ω

end process


section basic
variable {ρt : Vec n → ℝ} {a : ℝ}

lemma measurableSet_hC : ∀ h : Hist, MeasurableSet (hC (n := n) h)
  | [] => MeasurableSet.univ
  | (j, b) :: h => by
    cases b
    · simp only [hC, Bool.false_eq_true, ↓reduceIte]
      refine (measurableSet_hC h).inter (measurableSet_lt ?_ measurable_const)
      fun_prop
    · simpa [hC] using measurableSet_hC h

lemma measurable_psi (hm : Measurable ρt) (h : Hist) : Measurable (psi ρt h) :=
  hm.indicator (measurableSet_hC h)

lemma psi_nonneg (h0 : ∀ x, 0 ≤ ρt x) (h : Hist) (w : Vec n) : 0 ≤ psi ρt h w := by
  unfold psi; by_cases hw : w ∈ hC h
  · rw [Set.indicator_of_mem hw]; exact h0 w
  · rw [Set.indicator_of_notMem hw]

lemma psi_le (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a) (h : Hist) (w : Vec n) :
    psi ρt h w ≤ Real.exp a := by
  unfold psi; by_cases hw : w ∈ hC h
  · rw [Set.indicator_of_mem hw]; exact hle w
  · rw [Set.indicator_of_notMem hw]; exact (Real.exp_pos a).le

lemma Zl_le (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a) (h : Hist) (y : Vec n) :
    Zl ρt h y ≤ ENNReal.ofReal (Real.exp a) := by
  unfold Zl
  calc ∫⁻ g, ENNReal.ofReal (psi ρt h (y + (hE h)ᗮ.starProjection g)) ∂(gaussVec n)
      ≤ ∫⁻ _g, ENNReal.ofReal (Real.exp a) ∂(gaussVec n) :=
        lintegral_mono fun g => ENNReal.ofReal_le_ofReal (psi_le h0 hle h _)
    _ = ENNReal.ofReal (Real.exp a) := by simp

lemma Zl_ne_top (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a) (h : Hist) (y : Vec n) :
    Zl ρt h y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Zl_le h0 hle h y)

lemma ofReal_Zr (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a) (h : Hist) (y : Vec n) :
    ENNReal.ofReal (Zr ρt h y) = Zl ρt h y := ENNReal.ofReal_toReal (Zl_ne_top h0 hle h y)

lemma Zr_nonneg (h : Hist) (y : Vec n) : 0 ≤ Zr ρt h y := ENNReal.toReal_nonneg

lemma measurable_phi (hm : Measurable ρt) (h : Hist) (y : Vec n) : Measurable (phi ρt h y) := by
  unfold phi
  exact ((measurable_psi hm h).comp (measurable_const_add y)).div_const _

/-- integral formula for the bulk law -/
lemma lintegral_bulk (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h : Hist) (y : Vec n)
    (G : Vec n → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂(bulk ρt h y) = ENNReal.ofReal (Zr ρt h y)⁻¹ *
      ∫⁻ g, G ((hE h)ᗮ.starProjection g) *
        ENNReal.ofReal (psi ρt h (y + (hE h)ᗮ.starProjection g)) ∂(gaussVec n) := by
  unfold bulk bulkLawOn subGauss
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_phi hm h y).ennreal_ofReal hG,
    lintegral_map (((measurable_phi hm h y).ennreal_ofReal).mul hG)
      (ContinuousLinearMap.measurable _), ← lintegral_const_mul]
  · congr 1; funext g
    simp only [Pi.mul_apply, phi, div_eq_mul_inv]
    rw [ENNReal.ofReal_mul (psi_nonneg h0 h _)]; ring
  · exact (hG.comp (ContinuousLinearMap.measurable _)).mul
      ((measurable_psi hm h).comp ((measurable_const_add y).comp
        (ContinuousLinearMap.measurable _))).ennreal_ofReal

lemma lintegral_law (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h : Hist) (y : Vec n)
    (G : Vec n → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂(law ρt h y) = ENNReal.ofReal (Zr ρt h y)⁻¹ *
      ∫⁻ g, G (y + (hE h)ᗮ.starProjection g) *
        ENNReal.ofReal (psi ρt h (y + (hE h)ᗮ.starProjection g)) ∂(gaussVec n) := by
  unfold law componentLaw
  rw [lintegral_map hG (measurable_const_add y)]
  exact lintegral_bulk hm h0 h y _ (hG.comp (measurable_const_add y))

end basic


section basic2
variable {ρt : Vec n → ℝ} {a : ℝ}

lemma measurable_Zl (hm : Measurable ρt) (h : Hist) : Measurable (Zl ρt h) := by
  unfold Zl
  refine Measurable.lintegral_prod_right' (f := fun p : Vec n × Vec n =>
    ENNReal.ofReal (psi ρt h (p.1 + (hE h)ᗮ.starProjection p.2))) ?_
  exact ((measurable_psi hm h).comp (measurable_fst.add
    ((ContinuousLinearMap.measurable _).comp measurable_snd))).ennreal_ofReal

lemma measurable_Zr (hm : Measurable ρt) (h : Hist) : Measurable (Zr ρt h) :=
  (measurable_Zl hm h).ennreal_toReal

lemma measurable_lintegral_law (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h : Hist)
    (G : Vec n → ℝ≥0∞) (hG : Measurable G) :
    Measurable (fun y => ∫⁻ z, G z ∂(law ρt h y)) := by
  simp_rw [lintegral_law hm h0 h _ G hG]
  refine ((measurable_Zr hm h).inv.ennreal_ofReal).mul ?_
  refine Measurable.lintegral_prod_right' (f := fun p : Vec n × Vec n =>
    G (p.1 + (hE h)ᗮ.starProjection p.2) *
      ENNReal.ofReal (psi ρt h (p.1 + (hE h)ᗮ.starProjection p.2))) ?_
  have hp : Measurable (fun p : Vec n × Vec n => p.1 + (hE h)ᗮ.starProjection p.2) :=
    measurable_fst.add ((ContinuousLinearMap.measurable _).comp measurable_snd)
  exact (hG.comp hp).mul ((measurable_psi hm h).comp hp).ennreal_ofReal

lemma measurable_bulk_apply (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h : Hist)
    (S : Set (Vec n)) (hS : MeasurableSet S) :
    Measurable (fun y => bulk ρt h y S) := by
  have : ∀ y, bulk ρt h y S = ∫⁻ z, S.indicator 1 z ∂(bulk ρt h y) := fun y => by
    rw [lintegral_indicator_one hS]
  simp_rw [this, lintegral_bulk hm h0 h _ _ (measurable_one.indicator hS)]
  refine ((measurable_Zr hm h).inv.ennreal_ofReal).mul ?_
  refine Measurable.lintegral_prod_right' (f := fun p : Vec n × Vec n =>
    S.indicator 1 ((hE h)ᗮ.starProjection p.2) *
      ENNReal.ofReal (psi ρt h (p.1 + (hE h)ᗮ.starProjection p.2))) ?_
  have hp : Measurable (fun p : Vec n × Vec n => p.1 + (hE h)ᗮ.starProjection p.2) :=
    measurable_fst.add ((ContinuousLinearMap.measurable _).comp measurable_snd)
  exact ((measurable_one.indicator hS).comp ((ContinuousLinearMap.measurable _).comp
    measurable_snd)).mul ((measurable_psi hm h).comp hp).ennreal_ofReal

lemma Zl_mul_lintegral_law (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x)
    (hle : ∀ x, ρt x ≤ Real.exp a) (h : Hist) (y : Vec n)
    (G : Vec n → ℝ≥0∞) (hG : Measurable G) :
    Zl ρt h y * ∫⁻ z, G z ∂(law ρt h y) =
      ∫⁻ g, G (y + (hE h)ᗮ.starProjection g) *
        ENNReal.ofReal (psi ρt h (y + (hE h)ᗮ.starProjection g)) ∂(gaussVec n) := by
  rw [lintegral_law hm h0 h y G hG, ← mul_assoc]
  have hp : Measurable (fun g : Vec n => y + (hE h)ᗮ.starProjection g) :=
    (measurable_const_add y).comp (ContinuousLinearMap.measurable _)
  by_cases hZ : Zl ρt h y = 0
  · rw [hZ, zero_mul, zero_mul, eq_comm]
    have hz : (fun g => ENNReal.ofReal (psi ρt h (y + (hE h)ᗮ.starProjection g))) =ᵐ[gaussVec n] 0 :=
      (lintegral_eq_zero_iff ((measurable_psi hm h).comp hp).ennreal_ofReal).1 hZ
    refine (lintegral_eq_zero_iff ((hG.comp hp).mul ((measurable_psi hm h).comp hp).ennreal_ofReal)).2 ?_
    filter_upwards [hz] with g hg
    simp only [Pi.zero_apply] at hg
    show G (y + (hE h)ᗮ.starProjection g) *
      ENNReal.ofReal (psi ρt h (y + (hE h)ᗮ.starProjection g)) = 0
    rw [hg, mul_zero]
  · have hpos : 0 < Zr ρt h y := by
      unfold Zr; exact ENNReal.toReal_pos hZ (Zl_ne_top h0 hle h y)
    rw [← ofReal_Zr h0 hle h y, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one, one_mul]

lemma law_ae (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h : Hist) (y : Vec n) (hy : y ∈ hE h) :
    ∀ᵐ w ∂(law ρt h y), (hE h).starProjection w = y ∧ w ∈ hC h := by
  have hB : MeasurableSet {w : Vec n | ¬ ((hE h).starProjection w = y ∧ w ∈ hC h)} := by
    refine (MeasurableSet.inter ?_ (measurableSet_hC h)).compl
    exact measurableSet_eq_fun (ContinuousLinearMap.measurable _) measurable_const
  rw [ae_iff, ← lintegral_indicator_one hB, lintegral_law hm h0 h y _
    (measurable_one.indicator hB)]
  convert mul_zero _
  convert lintegral_zero with g
  have h1 : (hE h).starProjection (y + (hE h)ᗮ.starProjection g) = y := by
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hy,
      (Submodule.starProjection_apply_eq_zero_iff (hE h)).2
        (Submodule.starProjection_apply_mem _ _), add_zero]
  by_cases hc : y + (hE h)ᗮ.starProjection g ∈ hC h
  · rw [Set.indicator_of_notMem (by show ¬ ¬ _; exact not_not.2 ⟨h1, hc⟩), zero_mul]
  · rw [show psi ρt h (y + (hE h)ᗮ.starProjection g) = 0 from Set.indicator_of_notMem hc _,
      ENNReal.ofReal_zero, mul_zero]

end basic2


section histmeas
variable {ρt : Vec n → ℝ} {a : ℝ}

lemma measurableSet_testSet (h : Hist) (j : ℕ) :
    MeasurableSet {z : Vec n | thr j ≤ |⟪dirOf (hE h) j, z⟫|} :=
  measurableSet_le measurable_const (by fun_prop)

lemma measurableSet_viol (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h : Hist) (j : ℕ) :
    MeasurableSet {ω : Vec n | viol ρt h ((hE h).starProjection ω) j} :=
  measurableSet_lt measurable_const
    ((measurable_bulk_apply hm h0 h _ (measurableSet_testSet h j)).comp
      (ContinuousLinearMap.measurable _))

lemma measurableSet_step (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h h' : Hist) :
    MeasurableSet {ω : Vec n | step ρt h ω = h'} := by
  classical
  set V : ℕ → Set (Vec n) := fun j => {ω | viol ρt h ((hE h).starProjection ω) j} with hV
  have hVm : ∀ j, MeasurableSet (V j) := fun j => measurableSet_viol hm h0 h j
  set Q : ℕ → Set (Vec n) := fun j => {ω | thr j ≤ |⟪dirOf (hE h) j, ω⟫|} with hQ
  have key : {ω : Vec n | step ρt h ω = h'} =
      ((⋃ j, V j)ᶜ ∩ {_ω | h = h'}) ∪
        ⋃ j, ((V j ∩ ⋂ i ∈ Finset.range j, (V i)ᶜ) ∩
          ((Q j ∩ {_ω | (j, true) :: h = h'}) ∪ ((Q j)ᶜ ∩ {_ω | (j, false) :: h = h'}))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iUnion, Finset.mem_range, Set.mem_iInter, hV, hQ, step]
    split_ifs with hv
    · constructor
      · intro hs
        right
        refine ⟨Nat.find hv, ⟨Nat.find_spec hv, fun i hi => Nat.find_min hv hi⟩, ?_⟩
        by_cases hq : thr (Nat.find hv) ≤ |⟪dirOf (hE h) (Nat.find hv), ω⟫|
        · left; exact ⟨hq, by simpa [hq] using hs⟩
        · right; exact ⟨hq, by simpa [hq] using hs⟩
      · rintro (⟨hn, _⟩ | ⟨j, ⟨hj, hmin⟩, hq⟩)
        · exact absurd hv (by simpa using hn)
        · have hjf : Nat.find hv = j := by
            rw [Nat.find_eq_iff]; exact ⟨hj, fun i hi => hmin i hi⟩
          subst hjf
          rcases hq with ⟨hq, he⟩ | ⟨hq, he⟩
          · simpa [hq] using he
          · simpa [hq] using he
    · constructor
      · intro hs; left; exact ⟨by simpa using hv, hs⟩
      · rintro (⟨_, hs⟩ | ⟨j, ⟨hj, _⟩, _⟩)
        · exact hs
        · exact absurd ⟨j, hj⟩ hv
  rw [key]
  refine (MeasurableSet.inter (MeasurableSet.iUnion hVm).compl (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun j => ?_)
  refine ((hVm j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hVm i).compl)).inter
    ?_
  exact ((measurableSet_testSet h j).inter (MeasurableSet.const _)).union
    ((measurableSet_testSet h j).compl.inter (MeasurableSet.const _))

lemma measurable_comp_hist (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) {β : Type*}
    [MeasurableSpace β] (k : ℕ) :
    ∀ (F : Hist → Vec n → β), (∀ h, Measurable (F h)) →
      Measurable (fun ω => F (hist ρt k ω) ω) := by
  induction k with
  | zero => intro F hF; simpa [hist] using hF []
  | succ k ih =>
    intro F hF
    exact ih (fun h ω => F (step ρt h ω) ω) fun h =>
      meas_piece (step ρt h) (measurableSet_step hm h0 h) F hF

lemma measurableSet_hist (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (k : ℕ) (h : Hist) :
    MeasurableSet {ω : Vec n | hist ρt k ω = h} := by
  classical
  have := measurable_comp_hist hm h0 k (fun h' (_ : Vec n) => decide (h' = h))
    (fun _ => measurable_const)
  have h2 := this (measurableSet_singleton true)
  convert h2 using 1
  ext ω; simp

end histmeas


section cons
variable {ρt : Vec n → ℝ}

lemma proj_eq_of_le {E F : Submodule ℝ (Vec n)} (hEF : E ≤ F) {w w' : Vec n}
    (h : F.starProjection w' = F.starProjection w) : E.starProjection w' = E.starProjection w := by
  rw [← Submodule.starProjection_comp_starProjection_of_le hEF, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h]

lemma step_cases (h : Hist) (ω : Vec n) :
    step ρt h ω = h ∨ ∃ j b, step ρt h ω = (j, b) :: h := by
  unfold step; split_ifs
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl rfl

lemma hE_cons_le (j : ℕ) (b : Bool) (h : Hist) : hE (n := n) h ≤ hE ((j, b) :: h) := by
  cases b <;> simp [hE]

lemma hC_cons_sub (j : ℕ) (b : Bool) (h : Hist) : hC (n := n) ((j, b) :: h) ⊆ hC h := by
  cases b <;> simp [hC]

lemma hE_le_step (h : Hist) (ω : Vec n) : hE (n := n) h ≤ hE (n := n) (step ρt h ω) := by
  rcases step_cases (ρt := ρt) h ω with e | ⟨j, b, e⟩ <;> rw [e]
  exact hE_cons_le j b h

lemma hC_step_sub (h : Hist) (ω : Vec n) : hC (n := n) (step ρt h ω) ⊆ hC (n := n) h := by
  rcases step_cases (ρt := ρt) h ω with e | ⟨j, b, e⟩ <;> rw [e]
  exact hC_cons_sub j b h

lemma inner_eq_of_proj {E : Submodule ℝ (Vec n)} {u w w' : Vec n} (hu : u ∈ E)
    (h : E.starProjection w' = E.starProjection w) : ⟪u, w'⟫ = ⟪u, w⟫ := by
  rw [← Submodule.starProjection_eq_self_iff.2 hu, Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right, h]

lemma step_eq_of (h : Hist) (ω ω' : Vec n)
    (hP : (hE h).starProjection ω' = (hE h).starProjection ω)
    (hP' : (hE (step ρt h ω)).starProjection ω' = (hE (step ρt h ω)).starProjection ω)
    (hc : ω' ∈ hC (step ρt h ω)) : step ρt h ω' = step ρt h ω := by
  classical
  unfold step at hP' hc ⊢
  simp only [hP] at hP' hc ⊢
  split_ifs with hv
  · rw [dif_pos hv] at hP' hc
    set j := Nat.find hv
    set u := dirOf (hE h) j
    have hdec : decide (thr j ≤ |⟪u, ω'⟫|) = decide (thr j ≤ |⟪u, ω⟫|) := by
      by_cases hq : thr j ≤ |⟪u, ω⟫|
      · simp only [hq, decide_true] at hP'
        have hu : u ∈ hE ((j, true) :: h) := by
          simp only [hE, ↓reduceIte]
          exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
        rw [inner_eq_of_proj hu hP']
      · simp only [hq, decide_false] at hc
        simp only [hC, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hc
        rw [decide_eq_decide]
        constructor
        · intro h1; exact absurd h1 (not_le.2 hc.2)
        · intro h1; exact absurd h1 hq
    rw [hdec]
  · rfl

lemma hist_eq_of (k : ℕ) : ∀ ω ω' : Vec n,
    (hE (hist ρt k ω)).starProjection ω' = (hE (hist ρt k ω)).starProjection ω →
    ω' ∈ hC (hist ρt k ω) → hist ρt k ω' = hist ρt k ω := by
  induction k with
  | zero => intro ω ω' _ _; rfl
  | succ k ih =>
    intro ω ω' hP hc
    simp only [hist] at hP hc ⊢
    have hP0 := proj_eq_of_le (hE_le_step (ρt := ρt) (hist ρt k ω) ω) hP
    have hc0 := hC_step_sub (ρt := ρt) (hist ρt k ω) ω hc
    rw [ih ω ω' hP0 hc0]
    exact step_eq_of _ ω ω' hP0 hP hc

end cons


section decomp
variable {ρt : Vec n → ℝ} {a : ℝ}

lemma thr_pos (j : ℕ) : 0 < thr j := by unfold thr; positivity

lemma dirOf_mem (E : Submodule ℝ (Vec n)) (j : ℕ) : dirOf E j ∈ Eᗮ :=
  Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

lemma norm_dirOf (E : Submodule ℝ (Vec n)) (j : ℕ) (hne : dirOf E j ≠ 0) : ‖dirOf E j‖ = 1 := by
  unfold dirOf at hne ⊢
  have : Eᗮ.starProjection (dvec n j) ≠ 0 := by intro h0; apply hne; rw [h0, smul_zero]
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]

lemma dirOf_ne_zero_of_viol {h : Hist} {y : Vec n} {j : ℕ} (hv : viol ρt h y j) :
    dirOf (n := n) (hE h) j ≠ 0 := by
  intro h0
  unfold viol at hv
  rw [h0] at hv
  have : {z : Vec n | thr j ≤ |⟪(0 : Vec n), z⟫|} = ∅ := by
    ext z; simp [inner_zero_left, not_le.2 (thr_pos j)]
  rw [this, measure_empty] at hv
  exact ENNReal.not_lt_zero hv

open Classical in
lemma step_of_viol {h : Hist} {y ω' : Vec n} (hv : ∃ j, viol ρt h y j)
    (hy : (hE h).starProjection ω' = y) :
    step ρt h ω' = (Nat.find hv, decide (thr (Nat.find hv) ≤
      |⟪dirOf (hE h) (Nat.find hv), ω'⟫|)) :: h := by
  subst hy
  unfold step; rw [dif_pos hv]

lemma step_of_not_viol {h : Hist} {y ω' : Vec n} (hv : ¬ ∃ j, viol ρt h y j)
    (hy : (hE h).starProjection ω' = y) : step ρt h ω' = h := by
  subst hy
  unfold step; rw [dif_neg hv]

lemma proj_congr {E F : Submodule ℝ (Vec n)} (h : E = F) (x : Vec n) :
    E.starProjection x = F.starProjection x := by subst h; rfl

lemma Zl_eq_of {ρt : Vec n → ℝ} {h' : Hist} {F : Submodule ℝ (Vec n)} (hF : hE h' = F)
    (y : Vec n) : Zl ρt h' y =
      ∫⁻ g, ENNReal.ofReal (psi ρt h' (y + Fᗮ.starProjection g)) ∂(gaussVec n) := by
  unfold Zl; congr 1; funext g
  rw [proj_congr (congrArg Submodule.orthogonal hF)]

lemma proj_shift {E : Submodule ℝ (Vec n)} {y : Vec n} (hy : y ∈ E) (g : Vec n) :
    E.starProjection (y + Eᗮ.starProjection g) = y := by
  rw [map_add, Submodule.starProjection_eq_self_iff.2 hy,
    (Submodule.starProjection_apply_eq_zero_iff E).2 (Submodule.starProjection_apply_mem _ _),
    add_zero]

lemma measurable_next (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (Φ : Hist → Vec n → ℝ≥0∞)
    (hΦ : ∀ h, Measurable (Φ h)) (h : Hist) :
    Measurable (fun ω' => Φ (step ρt h ω') ((hE (step ρt h ω')).starProjection ω')) :=
  meas_piece (step ρt h) (measurableSet_step hm h0 h)
    (fun h' ω' => Φ h' ((hE h').starProjection ω'))
    (fun h' => (hΦ h').comp (ContinuousLinearMap.measurable _))

lemma psi_off (h : Hist) (j : ℕ) (w : Vec n) :
    psi ρt ((j, false) :: h) w =
      {w : Vec n | |⟪dirOf (hE h) j, w⟫| < thr j}.indicator (psi ρt h) w := by
  unfold psi
  simp only [hC, Bool.false_eq_true, ↓reduceIte]
  rw [Set.inter_comm, Set.indicator_indicator]

/-- terminal states: the next state is the same state -/
lemma lintegral_next_term (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (Φ : Hist → Vec n → ℝ≥0∞)
    (hΦ : ∀ h, Measurable (Φ h)) (h : Hist) (y : Vec n) (hy : y ∈ hE h)
    (hv : ¬ ∃ j, viol ρt h y j) :
    ∫⁻ ω', Φ (step ρt h ω') ((hE (step ρt h ω')).starProjection ω') ∂(law ρt h y) =
      Φ h y * law ρt h y Set.univ := by
  rw [← lintegral_const, ← setLIntegral_univ (μ := law ρt h y)]
  rw [setLIntegral_univ]
  refine lintegral_congr_ae ?_
  filter_upwards [law_ae hm h0 h y hy] with ω' hω'
  rw [step_of_not_viol hv hω'.1, hω'.1]

open Classical in
/-- the one-step decomposition at a nonterminal state -/
lemma lintegral_next_decomp (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x)
    (Φ : Hist → Vec n → ℝ≥0∞) (hΦ : ∀ h, Measurable (Φ h)) (h : Hist) (y : Vec n)
    (hy : y ∈ hE h) (hv : ∃ j, viol ρt h y j) :
    ∫⁻ ω', Φ (step ρt h ω') ((hE (step ρt h ω')).starProjection ω') ∂(law ρt h y) =
      ENNReal.ofReal (Zr ρt h y)⁻¹ *
        (Φ ((Nat.find hv, false) :: h) y * Zl ρt ((Nat.find hv, false) :: h) y +
          ∫⁻ t, {t : ℝ | thr (Nat.find hv) ≤ |t|}.indicator (fun t =>
            Φ ((Nat.find hv, true) :: h) (y + t • dirOf (hE h) (Nat.find hv)) *
              Zl ρt ((Nat.find hv, true) :: h) (y + t • dirOf (hE h) (Nat.find hv))) t
            ∂(gaussianReal 0 1)) := by
  set j := Nat.find hv with hj
  set u := dirOf (hE h) j with hu
  set x := thr j with hx
  set E := hE h with hE'
  have huE : u ∈ Eᗮ := dirOf_mem E j
  have hu1 : ‖u‖ = 1 := norm_dirOf E j (dirOf_ne_zero_of_viol (Nat.find_spec hv))
  have huy : ⟪u, y⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hy huE
  have hEfix : hE ((j, true) :: h) = E ⊔ ℝ ∙ u := by simp [hE, hE', hu]
  have hEoff : hE ((j, false) :: h) = E := by simp [hE, hE']
  rw [lintegral_law hm h0 h y _ (measurable_next hm h0 Φ hΦ h)]
  congr 1
  -- pointwise description of the integrand
  have hpt : ∀ g : Vec n,
      Φ (step ρt h (y + Eᗮ.starProjection g))
          ((hE (step ρt h (y + Eᗮ.starProjection g))).starProjection (y + Eᗮ.starProjection g)) *
        ENNReal.ofReal (psi ρt h (y + Eᗮ.starProjection g)) =
      {z : Vec n | |⟪u, z⟫| < x}.indicator (fun z => Φ ((j, false) :: h) y *
          ENNReal.ofReal (psi ρt h (y + z))) (Eᗮ.starProjection g) +
      {z : Vec n | x ≤ |⟪u, z⟫|}.indicator (fun z => Φ ((j, true) :: h) (y + ⟪u, z⟫ • u) *
          ENNReal.ofReal (psi ρt h (y + z))) (Eᗮ.starProjection g) := by
    intro g
    have hP := proj_shift hy g
    rw [step_of_viol hv hP]
    have hin : ⟪u, y + Eᗮ.starProjection g⟫ = ⟪u, Eᗮ.starProjection g⟫ := by
      rw [inner_add_right, huy, zero_add]
    rw [← hj, ← hu, ← hx, hin]
    by_cases hq : x ≤ |⟪u, Eᗮ.starProjection g⟫|
    · rw [Set.indicator_of_notMem (by simpa using hq), Set.indicator_of_mem (by simpa using hq),
        zero_add]
      simp only [hq, decide_true]
      rw [proj_congr hEfix, proj_sup_singleton E u hu1 huE, hP, hin]
    · rw [Set.indicator_of_mem (by simpa using hq), Set.indicator_of_notMem (by simpa using hq),
        add_zero]
      simp only [hq, decide_false]
      rw [proj_congr hEoff, hP]
  refine (lintegral_congr hpt).trans ?_
  have hmeasA : Measurable ({z : Vec n | |⟪u, z⟫| < x}.indicator (fun z => Φ ((j, false) :: h) y *
          ENNReal.ofReal (psi ρt h (y + z)))) :=
    (measurable_const.mul ((measurable_psi hm h).comp (measurable_const_add y)).ennreal_ofReal
      ).indicator (measurableSet_lt (by fun_prop) measurable_const)
  have hmeasB : Measurable ({z : Vec n | x ≤ |⟪u, z⟫|}.indicator (fun z =>
      Φ ((j, true) :: h) (y + ⟪u, z⟫ • u) * ENNReal.ofReal (psi ρt h (y + z)))) :=
    (((hΦ _).comp (by fun_prop)).mul
      ((measurable_psi hm h).comp (measurable_const_add y)).ennreal_ofReal).indicator
      (measurableSet_le measurable_const (by fun_prop))
  rw [lintegral_add_left (f := fun g => {z : Vec n | |⟪u, z⟫| < x}.indicator
      (fun z => Φ ((j, false) :: h) y * ENNReal.ofReal (psi ρt h (y + z))) (Eᗮ.starProjection g))
    (hmeasA.comp (ContinuousLinearMap.measurable _))]
  congr 1
  · -- off branch
    rw [Zl_eq_of hEoff, ← lintegral_const_mul (f := fun g => ENNReal.ofReal
      (psi ρt ((j, false) :: h) (y + Eᗮ.starProjection g))) _
      ((measurable_psi hm _).comp (by fun_prop)).ennreal_ofReal]
    congr 1; funext g
    rw [psi_off]
    by_cases hq : |⟪u, y + Eᗮ.starProjection g⟫| < x
    · have hq' : |⟪u, Eᗮ.starProjection g⟫| < x := by
        rwa [inner_add_right, huy, zero_add] at hq
      rw [Set.indicator_of_mem (show Eᗮ.starProjection g ∈ {z : Vec n | |⟪u, z⟫| < x} from hq'),
        Set.indicator_of_mem (show y + Eᗮ.starProjection g ∈
          {w : Vec n | |⟪dirOf (hE h) j, w⟫| < thr j} from hq)]
    · have hq' : ¬ |⟪u, Eᗮ.starProjection g⟫| < x := by
        rwa [inner_add_right, huy, zero_add] at hq
      rw [Set.indicator_of_notMem (show Eᗮ.starProjection g ∉ {z : Vec n | |⟪u, z⟫| < x} from hq'),
        Set.indicator_of_notMem (show y + Eᗮ.starProjection g ∉
          {w : Vec n | |⟪dirOf (hE h) j, w⟫| < thr j} from hq)]
      simp
  · -- fix branch
    rw [gauss_split E u hu1 huE _ hmeasB]
    congr 1; funext t
    have hW' : ∀ g : Vec n, ⟪u, (E ⊔ ℝ ∙ u)ᗮ.starProjection g⟫ = 0 := fun g =>
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
        (Submodule.starProjection_apply_mem _ _)
    have hinner : ∀ g : Vec n, ⟪u, t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g⟫ = t := by
      intro g
      rw [inner_add_right, hW', add_zero, inner_smul_right, real_inner_self_eq_norm_sq, hu1]
      ring
    by_cases hq : x ≤ |t|
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | x ≤ |t|} from hq)]
      have e : ∀ g, {z : Vec n | x ≤ |⟪u, z⟫|}.indicator (fun z => Φ ((j, true) :: h)
          (y + ⟪u, z⟫ • u) * ENNReal.ofReal (psi ρt h (y + z))) (t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g)
          = Φ ((j, true) :: h) (y + t • u) *
            ENNReal.ofReal (psi ρt h ((y + t • u) + (E ⊔ ℝ ∙ u)ᗮ.starProjection g)) := by
        intro g
        rw [Set.indicator_of_mem (show t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g ∈
          {z : Vec n | x ≤ |⟪u, z⟫|} by simp only [Set.mem_ofPred_eq, hinner]; exact hq),
          hinner, add_assoc]
      rw [lintegral_congr e, lintegral_const_mul (f := fun g => ENNReal.ofReal
        (psi ρt h (y + t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g))) _
        ((measurable_psi hm h).comp (by fun_prop)).ennreal_ofReal, Zl_eq_of hEfix]
      rfl
    · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | x ≤ |t|} from hq)]
      have e : ∀ g, {z : Vec n | x ≤ |⟪u, z⟫|}.indicator (fun z => Φ ((j, true) :: h)
          (y + ⟪u, z⟫ • u) * ENNReal.ofReal (psi ρt h (y + z))) (t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g)
          = 0 := by
        intro g
        rw [Set.indicator_of_notMem (show t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g ∉
          {z : Vec n | x ≤ |⟪u, z⟫|} by simp only [Set.mem_ofPred_eq, hinner]; exact hq)]
      rw [lintegral_congr e, lintegral_zero]

end decomp


section disint
variable {ρt : Vec n → ℝ} {a : ℝ}

lemma split_lemma (E : Submodule ℝ (Vec n)) (u : Vec n) (hu1 : ‖u‖ = 1) (huE : u ∈ Eᗮ) (x : ℝ)
    (K : Vec n → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ g, K (Eᗮ.starProjection g) ∂(gaussVec n) =
      ∫⁻ g, {z : Vec n | |⟪u, z⟫| < x}.indicator K (Eᗮ.starProjection g) ∂(gaussVec n) +
      ∫⁻ t, {t : ℝ | x ≤ |t|}.indicator
        (fun t => ∫⁻ g, K (t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g) ∂(gaussVec n)) t
          ∂(gaussianReal 0 1) := by
  have hS1 : MeasurableSet {z : Vec n | |⟪u, z⟫| < x} := measurableSet_lt (by fun_prop) measurable_const
  have hS2 : MeasurableSet {z : Vec n | x ≤ |⟪u, z⟫|} := measurableSet_le measurable_const (by fun_prop)
  have hpt : ∀ g, K (Eᗮ.starProjection g) =
      {z : Vec n | |⟪u, z⟫| < x}.indicator K (Eᗮ.starProjection g) +
      {z : Vec n | x ≤ |⟪u, z⟫|}.indicator K (Eᗮ.starProjection g) := by
    intro g
    by_cases hq : x ≤ |⟪u, Eᗮ.starProjection g⟫|
    · rw [Set.indicator_of_notMem (show Eᗮ.starProjection g ∉ {z : Vec n | |⟪u, z⟫| < x} by
        simpa using hq), Set.indicator_of_mem (show Eᗮ.starProjection g ∈
          {z : Vec n | x ≤ |⟪u, z⟫|} from hq), zero_add]
    · rw [Set.indicator_of_mem (show Eᗮ.starProjection g ∈ {z : Vec n | |⟪u, z⟫| < x} by
        simpa using hq), Set.indicator_of_notMem (show Eᗮ.starProjection g ∉
          {z : Vec n | x ≤ |⟪u, z⟫|} from hq), add_zero]
  rw [lintegral_congr hpt, lintegral_add_left (f := fun g => {z : Vec n | |⟪u, z⟫| < x}.indicator K
    (Eᗮ.starProjection g)) ((hK.indicator hS1).comp (ContinuousLinearMap.measurable _))]
  congr 1
  rw [gauss_split E u hu1 huE _ (hK.indicator hS2)]
  congr 1; funext t
  have hW' : ∀ g : Vec n, ⟪u, (E ⊔ ℝ ∙ u)ᗮ.starProjection g⟫ = 0 := fun g =>
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
      (Submodule.starProjection_apply_mem _ _)
  have hinner : ∀ g : Vec n, ⟪u, t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g⟫ = t := by
    intro g
    rw [inner_add_right, hW', add_zero, inner_smul_right, real_inner_self_eq_norm_sq, hu1]
    ring
  by_cases hq : x ≤ |t|
  · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | x ≤ |t|} from hq)]
    refine lintegral_congr fun g => ?_
    rw [Set.indicator_of_mem (show t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g ∈
      {z : Vec n | x ≤ |⟪u, z⟫|} by simp only [Set.mem_ofPred_eq, hinner]; exact hq)]
  · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | x ≤ |t|} from hq)]
    refine (lintegral_congr fun g => ?_).trans lintegral_zero
    rw [Set.indicator_of_notMem (show t • u + (E ⊔ ℝ ∙ u)ᗮ.starProjection g ∉
      {z : Vec n | x ≤ |⟪u, z⟫|} by simp only [Set.mem_ofPred_eq, hinner]; exact hq)]

open Classical in
/-- off and fix pieces of `∫ K(y+z) ψ(y+z)` at a nonterminal state -/
lemma split_state (hm : Measurable ρt) (h : Hist) (y : Vec n) (hy : y ∈ hE h)
    (hv : ∃ j, viol ρt h y j) (K : Vec n → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ g, K (y + (hE h)ᗮ.starProjection g) *
        ENNReal.ofReal (psi ρt h (y + (hE h)ᗮ.starProjection g)) ∂(gaussVec n) =
      ∫⁻ g, K (y + (hE ((Nat.find hv, false) :: h))ᗮ.starProjection g) *
        ENNReal.ofReal (psi ρt ((Nat.find hv, false) :: h)
          (y + (hE ((Nat.find hv, false) :: h))ᗮ.starProjection g)) ∂(gaussVec n) +
      ∫⁻ t, {t : ℝ | thr (Nat.find hv) ≤ |t|}.indicator (fun t =>
        ∫⁻ g, K ((y + t • dirOf (hE h) (Nat.find hv)) +
            (hE ((Nat.find hv, true) :: h))ᗮ.starProjection g) *
          ENNReal.ofReal (psi ρt ((Nat.find hv, true) :: h) ((y + t • dirOf (hE h) (Nat.find hv)) +
            (hE ((Nat.find hv, true) :: h))ᗮ.starProjection g)) ∂(gaussVec n)) t
        ∂(gaussianReal 0 1) := by
  set j := Nat.find hv with hj
  set u := dirOf (hE h) j with hu
  set x := thr j with hx
  set E := hE h with hE'
  have huE : u ∈ Eᗮ := dirOf_mem E j
  have hu1 : ‖u‖ = 1 := norm_dirOf E j (dirOf_ne_zero_of_viol (Nat.find_spec hv))
  have huy : ⟪u, y⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hy huE
  have hEfix : hE ((j, true) :: h) = E ⊔ ℝ ∙ u := by simp [hE, hE', hu]
  have hEoff : hE ((j, false) :: h) = E := by simp [hE, hE']
  simp_rw [proj_congr (congrArg Submodule.orthogonal hEoff),
    proj_congr (congrArg Submodule.orthogonal hEfix)]
  have hKm : Measurable (fun z => K (y + z) * ENNReal.ofReal (psi ρt h (y + z))) :=
    (hK.comp (measurable_const_add y)).mul
      ((measurable_psi hm h).comp (measurable_const_add y)).ennreal_ofReal
  rw [split_lemma E u hu1 huE x _ hKm]
  congr 1
  · refine lintegral_congr fun g => ?_
    rw [psi_off]
    have hin : ⟪u, y + Eᗮ.starProjection g⟫ = ⟪u, Eᗮ.starProjection g⟫ := by
      rw [inner_add_right, huy, zero_add]
    by_cases hq : |⟪u, Eᗮ.starProjection g⟫| < x
    · rw [Set.indicator_of_mem (show Eᗮ.starProjection g ∈ {z : Vec n | |⟪u, z⟫| < x} from hq),
        Set.indicator_of_mem (show y + Eᗮ.starProjection g ∈
          {w : Vec n | |⟪dirOf (hE h) j, w⟫| < thr j} by
            simp only [Set.mem_ofPred_eq]; rw [← hu, hin]; exact hq)]
    · rw [Set.indicator_of_notMem (show Eᗮ.starProjection g ∉ {z : Vec n | |⟪u, z⟫| < x} from hq),
        Set.indicator_of_notMem (show y + Eᗮ.starProjection g ∉
          {w : Vec n | |⟪dirOf (hE h) j, w⟫| < thr j} by
            simp only [Set.mem_ofPred_eq]; rw [← hu, hin]; exact hq)]
      simp
  · congr 1; funext t
    congr 1; funext t
    congr 1; funext g
    rw [add_assoc]
    rfl

/-- harmonicity of the component law under one step -/
lemma lintegral_next_law (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x)
    (hle : ∀ x, ρt x ≤ Real.exp a) (h : Hist) (y : Vec n) (hy : y ∈ hE h)
    (G : Vec n → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω', (∫⁻ z, G z ∂(law ρt (step ρt h ω') ((hE (step ρt h ω')).starProjection ω')))
      ∂(law ρt h y) = ∫⁻ z, G z ∂(law ρt h y) := by
  classical
  have hΦ : ∀ h', Measurable (fun y' => ∫⁻ z, G z ∂(law ρt h' y')) :=
    fun h' => measurable_lintegral_law hm h0 h' G hG
  by_cases hv : ∃ j, viol ρt h y j
  · rw [lintegral_next_decomp hm h0 (fun h' y' => ∫⁻ z, G z ∂(law ρt h' y')) hΦ h y hy hv,
      lintegral_law hm h0 h y G hG, split_state hm h y hy hv G hG]
    congr 1
    congr 1
    · rw [mul_comm, Zl_mul_lintegral_law hm h0 hle _ y G hG]
    · congr 1; funext t
      congr 1; funext t
      rw [mul_comm, Zl_mul_lintegral_law hm h0 hle _ _ G hG]
  · rw [lintegral_next_term hm h0 _ hΦ h y hy hv]
    by_cases hZ : Zl ρt h y = 0
    · have : law ρt h y = 0 := by
        ext S hS
        rw [← lintegral_indicator_one hS, lintegral_law hm h0 h y _ (measurable_one.indicator hS)]
        simp [Zr, hZ]
      simp [this]
    · have : law ρt h y Set.univ = 1 := by
        rw [← lintegral_one]
        have := Zl_mul_lintegral_law hm h0 hle h y (fun _ => 1) measurable_const
        simp only [one_mul] at this
        rw [← Zl] at this
        exact (ENNReal.mul_eq_left hZ (Zl_ne_top h0 hle h y)).1 this
      rw [this, mul_one]

end disint


section tower
variable {ρt : Vec n → ℝ} {a : ℝ}

/-- the projection of `ω` on the flat of its history at time `k` -/
noncomputable def yk (ρt : Vec n → ℝ) (k : ℕ) (ω : Vec n) : Vec n :=
  (hE (hist ρt k ω)).starProjection ω

lemma yk_mem (k : ℕ) (ω : Vec n) : yk ρt k ω ∈ hE (hist ρt k ω) :=
  Submodule.starProjection_apply_mem _ _

lemma ae_hist (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (k : ℕ) (ω : Vec n) :
    ∀ᵐ ω' ∂(law ρt (hist ρt k ω) (yk ρt k ω)),
      hist ρt k ω' = hist ρt k ω ∧ (hE (hist ρt k ω)).starProjection ω' = yk ρt k ω := by
  filter_upwards [law_ae hm h0 _ _ (yk_mem k ω)] with ω' hω'
  refine ⟨hist_eq_of k ω ω' ?_ hω'.2, hω'.1⟩
  rw [hω'.1, yk]

lemma lintegral_next_hist (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (k : ℕ) (ω : Vec n)
    (Φ : Hist → Vec n → ℝ≥0∞) :
    ∫⁻ ω', Φ (hist ρt (k + 1) ω') (yk ρt (k + 1) ω') ∂(law ρt (hist ρt k ω) (yk ρt k ω)) =
      ∫⁻ ω', Φ (step ρt (hist ρt k ω) ω') ((hE (step ρt (hist ρt k ω) ω')).starProjection ω')
        ∂(law ρt (hist ρt k ω) (yk ρt k ω)) := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_hist hm h0 k ω] with ω' hω'
  simp only [yk, hist, hω'.1]

lemma measurable_state (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (k : ℕ)
    (Φ : Hist → Vec n → ℝ≥0∞) (hΦ : ∀ h, Measurable (Φ h)) :
    Measurable (fun ω => Φ (hist ρt k ω) (yk ρt k ω)) :=
  measurable_comp_hist hm h0 k (fun h ω => Φ h ((hE h).starProjection ω))
    (fun h => (hΦ h).comp (ContinuousLinearMap.measurable _))

lemma law_nil (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (G : Vec n → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂(law ρt [] 0) =
      ∫⁻ z, G z ∂((gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))) := by
  have hP : ∀ g : Vec n, (hE (n := n) [])ᗮ.starProjection g = g := by
    intro g
    rw [proj_congr (show (hE (n := n) [])ᗮ = ⊤ by simp [hE]), Submodule.starProjection_top]
    rfl
  have hpsi : ∀ w : Vec n, psi ρt [] w = ρt w := fun w => by simp [psi, hC]
  have hZ : Zr ρt [] 0 = 1 := by
    simp only [Zr, Zl, hP, hpsi, zero_add, h1, ENNReal.toReal_one]
  rw [lintegral_law hm h0 [] 0 G hG, hZ, inv_one, ENNReal.ofReal_one, one_mul,
    lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hG]
  simp only [hP, hpsi, zero_add, Pi.mul_apply, mul_comm]

lemma tower (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (k : ℕ) :
    ∀ G : Vec n → ℝ≥0∞, Measurable G →
      ∫⁻ z, G z ∂((gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))) =
        ∫⁻ ω, (∫⁻ z, G z ∂(law ρt (hist ρt k ω) (yk ρt k ω)))
          ∂((gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))) := by
  set μ := (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) with hμ
  have hμ1 : μ Set.univ = 1 := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
  induction k with
  | zero =>
    intro G hG
    have : ∀ ω : Vec n, yk ρt 0 ω = 0 := fun ω => by simp [yk, hist, hE]
    simp only [this]
    simp only [hist]
    rw [law_nil hm h0 h1 G hG, lintegral_const, hμ1, mul_one]
  | succ k ih =>
    intro G hG
    have hH : Measurable (fun ω' => ∫⁻ z, G z ∂(law ρt (hist ρt (k + 1) ω') (yk ρt (k + 1) ω'))) :=
      measurable_state hm h0 (k + 1) _ (fun h => measurable_lintegral_law hm h0 h G hG)
    rw [ih _ hH, ih G hG]
    refine lintegral_congr fun ω => ?_
    rw [lintegral_next_hist hm h0 k ω
      (fun h' y' => ∫⁻ z, G z ∂(law ρt h' y')),
      lintegral_next_law hm h0 hle _ _ (yk_mem k ω) G hG]

end tower


section potential
variable {ρt : Vec n → ℝ} {a : ℝ}

/-- the potential `exp(σ/2 + (|y|² + dim E)/8)` -/
noncomputable def Vp (ρt : Vec n → ℝ) (a : ℝ) (h : Hist) (y : Vec n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((a - Real.log (Zr ρt h y)) / 2 +
    (‖y‖ ^ 2 + (Module.finrank ℝ (hE (n := n) h) : ℝ)) / 8))

lemma measurable_Vp (hm : Measurable ρt) (h : Hist) : Measurable (Vp ρt a h) := by
  unfold Vp
  refine Measurable.ennreal_ofReal (Real.measurable_exp.comp ?_)
  have := measurable_Zr hm h
  fun_prop

lemma real_piece (a Z Zo S T : ℝ) (hZ : 0 < Z) (hZo : 0 ≤ Zo) (hST : S = T) :
    Z⁻¹ * (Real.exp ((a - Real.log Zo) / 2 + S) * Zo) =
      (Zo / Z) * Real.exp (((a - Real.log Z) - Real.log (Zo / Z)) / 2 + T) := by
  subst hST
  rcases hZo.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_div h.ne' hZ.ne']
    have : (a - Real.log Z - (Real.log Zo - Real.log Z)) = a - Real.log Zo := by ring
    rw [this]; field_simp

lemma finrank_sup_dir (E : Submodule ℝ (Vec n)) (u : Vec n) (hu : u ≠ 0) (huE : u ∈ Eᗮ) :
    Module.finrank ℝ (E ⊔ ℝ ∙ u : Submodule ℝ (Vec n)) = Module.finrank ℝ E + 1 := by
  have hdis : E ⊓ ℝ ∙ u = ⊥ := by
    have h1 : (ℝ ∙ u) ≤ Eᗮ := (Submodule.span_singleton_le_iff_mem _ _).2 huE
    exact (Submodule.orthogonal_disjoint E).mono_right h1 |>.eq_bot
  have := Submodule.finrank_sup_add_finrank_inf_eq E (ℝ ∙ u)
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton hu] at this
  exact this

lemma norm_add_dir_sq (y u : Vec n) (t : ℝ) (hu : ‖u‖ = 1) (huy : ⟪u, y⟫ = 0) :
    ‖y + t • u‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [@norm_add_sq_real, inner_smul_right, real_inner_comm, huy, norm_smul, hu,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma Zr_pos_of_viol (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) {h : Hist} {y : Vec n} {j : ℕ}
    (hv : viol ρt h y j) : 0 < Zr ρt h y := by
  rcases (Zr_nonneg (ρt := ρt) h y).eq_or_lt with hz | hz
  · exfalso
    unfold viol at hv
    have hS := measurableSet_testSet (n := n) h j
    rw [← lintegral_indicator_one hS, lintegral_bulk hm h0 h y _ (measurable_one.indicator hS),
      ← hz] at hv
    simp at hv
  · exact hz

end potential


section potential2
variable {ρt : Vec n → ℝ} {a : ℝ}

lemma setLIntegral_ofReal_toReal_mul (B : Set ℝ) (hB : MeasurableSet B) (ν : Measure ℝ)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (hFt : ∀ t, F t ≠ ∞) (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ t in B, ENNReal.ofReal ((F t).toReal * c) ∂ν =
      ENNReal.ofReal c * ∫⁻ t, B.indicator F t ∂ν := by
  rw [lintegral_indicator hB, ← lintegral_const_mul _ hF]
  refine lintegral_congr fun t => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFt t), mul_comm]

open Classical in
lemma pot_state (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h : Hist) (y : Vec n) (hy : y ∈ hE h) (hv : ∃ j, viol ρt h y j) :
    ∫⁻ ω', Vp ρt a (step ρt h ω') ((hE (step ρt h ω')).starProjection ω') ∂(law ρt h y) +
      ENNReal.ofReal (1 / 20) ≤ Vp ρt a h y := by
  rw [lintegral_next_decomp hm h0 _ (fun h' => measurable_Vp hm h') h y hy hv]
  have hviol := Nat.find_spec hv
  set j := Nat.find hv with hj
  set u := dirOf (hE h) j with hu
  set x := thr j with hx
  set E := hE h with hE'
  have huE : u ∈ Eᗮ := dirOf_mem E j
  have hune : u ≠ 0 := dirOf_ne_zero_of_viol hviol
  have hu1 : ‖u‖ = 1 := norm_dirOf E j hune
  have huy : ⟪u, y⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hy huE
  have hEfix : hE ((j, true) :: h) = E ⊔ ℝ ∙ u := by simp [hE, hE', hu]
  have hEoff : hE ((j, false) :: h) = E := by simp [hE, hE']
  have hZ : 0 < Zr ρt h y := Zr_pos_of_viol hm h0 hviol
  set Z := Zr ρt h y with hZdef
  have hB : MeasurableSet {t : ℝ | x ≤ |t|} := measurableSet_le measurable_const (by fun_prop)
  have hZl : Zl ρt h y = ENNReal.ofReal Z := (ofReal_Zr h0 hle h y).symm
  have hcomp : Measurable (fun t : ℝ => y + t • u) :=
    (measurable_const_add y).comp (measurable_id.smul_const u)
  have hfixm : Measurable (fun t : ℝ => Zl ρt ((j, true) :: h) (y + t • u)) :=
    (measurable_Zl hm _).comp hcomp
  have hfixt : ∀ t : ℝ, Zl ρt ((j, true) :: h) (y + t • u) ≠ ∞ := fun t => Zl_ne_top h0 hle _ _
  -- total mass
  have hsum : ENNReal.ofReal (Zr ρt ((j, false) :: h) y / Z) +
      ∫⁻ t in {t : ℝ | x ≤ |t|}, ENNReal.ofReal (Zr ρt ((j, true) :: h) (y + t • u) / Z)
        ∂(gaussianReal 0 1) = 1 := by
    have hs := split_state hm h y hy hv (fun _ => 1) measurable_const
    simp only [one_mul] at hs
    change Zl ρt h y = Zl ρt ((j, false) :: h) y +
      ∫⁻ t, {t : ℝ | x ≤ |t|}.indicator (fun t => Zl ρt ((j, true) :: h) (y + t • u)) t
        ∂(gaussianReal 0 1) at hs
    simp only [Zr, div_eq_mul_inv]
    rw [setLIntegral_ofReal_toReal_mul _ hB _ _ hfixm hfixt _ (inv_nonneg.2 hZ.le),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Zl_ne_top h0 hle _ _),
      mul_comm, ← mul_add, ← hs, hZl, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le),
      inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  -- the violation
  have hviol' : ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6)) <
      ∫⁻ t in {t : ℝ | x ≤ |t|}, ENNReal.ofReal (Zr ρt ((j, true) :: h) (y + t • u) / Z)
        ∂(gaussianReal 0 1) := by
    have hS := measurableSet_testSet (n := n) h j
    unfold viol at hviol
    rw [← lintegral_indicator_one hS, lintegral_bulk hm h0 h y _ (measurable_one.indicator hS)]
      at hviol
    convert hviol using 1
    have hpt : ∀ g, {z : Vec n | thr j ≤ |⟪dirOf (hE h) j, z⟫|}.indicator (1 : Vec n → ℝ≥0∞)
        ((hE h)ᗮ.starProjection g) = {z : Vec n | thr j ≤ |⟪dirOf (hE h) j, z⟫|}.indicator (1 : Vec n → ℝ≥0∞)
        (y + (hE h)ᗮ.starProjection g) := by
      intro g
      have : ⟪dirOf (hE h) j, y + (hE h)ᗮ.starProjection g⟫ =
          ⟪dirOf (hE h) j, (hE h)ᗮ.starProjection g⟫ := by
        rw [inner_add_right, ← hu, huy, zero_add]
      simp only [Set.indicator, Set.mem_ofPred_eq, this, Pi.one_apply]
    simp_rw [hpt]
    rw [split_state hm h y hy hv _ (measurable_one.indicator hS)]
    have hoff : ∫⁻ g, {z : Vec n | thr j ≤ |⟪dirOf (hE h) j, z⟫|}.indicator (1 : Vec n → ℝ≥0∞)
        (y + (hE ((j, false) :: h))ᗮ.starProjection g) * ENNReal.ofReal (psi ρt ((j, false) :: h)
          (y + (hE ((j, false) :: h))ᗮ.starProjection g)) ∂(gaussVec n) = 0 := by
      refine (lintegral_congr fun g => ?_).trans lintegral_zero
      rw [psi_off]
      by_cases hq : thr j ≤ |⟪dirOf (hE h) j, y + (hE ((j, false) :: h))ᗮ.starProjection g⟫|
      · rw [Set.indicator_of_notMem (show y + (hE ((j, false) :: h))ᗮ.starProjection g ∉
          {w : Vec n | |⟪dirOf (hE h) j, w⟫| < thr j} by simpa using hq)]
        simp
      · rw [Set.indicator_of_notMem (show y + (hE ((j, false) :: h))ᗮ.starProjection g ∉
          {z : Vec n | thr j ≤ |⟪dirOf (hE h) j, z⟫|} from hq)]
        simp
    rw [hoff, zero_add]
    simp only [Zr, div_eq_mul_inv]
    rw [setLIntegral_ofReal_toReal_mul _ hB _ _ hfixm hfixt _ (inv_nonneg.2 hZ.le)]
    congr 1
    refine lintegral_congr fun t => ?_
    refine congrFun (Set.indicator_congr fun t ht => ?_) t
    symm
    change ∫⁻ g, _ * _ ∂(gaussVec n) = Zl ρt ((j, true) :: h) (y + t • u)
    unfold Zl
    refine lintegral_congr fun g => ?_
    have hW' : ⟪u, (hE ((j, true) :: h))ᗮ.starProjection g⟫ = 0 := by
      rw [proj_congr (congrArg Submodule.orthogonal hEfix)]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
        (Submodule.starProjection_apply_mem _ _)
    have hin : ⟪dirOf (hE h) j, y + t • u + (hE ((j, true) :: h))ᗮ.starProjection g⟫ = t := by
      rw [← hu, inner_add_right, inner_add_right, huy, hW', inner_smul_right,
        real_inner_self_eq_norm_sq, hu1]
      ring
    rw [Set.indicator_of_mem (show y + t • u + (hE ((j, true) :: h))ᗮ.starProjection g ∈
      {z : Vec n | thr j ≤ |⟪dirOf (hE h) j, z⟫|} by
        simp only [Set.mem_ofPred_eq, hin]; exact ht)]
    rw [Pi.one_apply, one_mul]
  -- apply the numerical lemma
  have key := pot_step (a - Real.log Z) ((‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ)) / 8) x
    (Zr ρt ((j, false) :: h) y / Z) (fun t => Zr ρt ((j, true) :: h) (y + t • u) / Z)
    (by positivity) (thr_pos j) (((measurable_Zr hm ((j, true) :: h)).comp hcomp).div_const Z)
    (fun t => div_nonneg (Zr_nonneg _ _) hZ.le)
    (fun t => by
      rw [Real.exp_sub, Real.exp_log hZ]
      exact div_le_div_of_nonneg_right (by
        have := Zl_le h0 hle ((j, true) :: h) (y + t • u)
        unfold Zr; exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos a).le this) hZ.le)
    (div_nonneg (Zr_nonneg _ _) hZ.le) hsum hviol'
  refine le_trans (le_of_eq ?_) key
  rw [mul_add]
  congr 1
  congr 1
  · -- off piece
    rw [Vp, ← ofReal_Zr h0 hle, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le)]
    · congr 1
      exact real_piece a Z _ _ _ hZ (Zr_nonneg _ _)
        (by rw [congrArg (fun F : Submodule ℝ (Vec n) => (Module.finrank ℝ F : ℝ)) hEoff])
  · -- fix piece
    rw [← lintegral_const_mul (f := fun t => {t : ℝ | x ≤ |t|}.indicator (fun t =>
      Vp ρt a ((j, true) :: h) (y + t • u) * Zl ρt ((j, true) :: h) (y + t • u)) t) _
      ((((measurable_Vp hm _).comp hcomp).mul hfixm).indicator hB), ← lintegral_indicator hB]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ {t : ℝ | x ≤ |t|}
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Vp, ← ofReal_Zr h0 hle,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le)]
      congr 1
      rw [real_piece a Z _ _ ((‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ)) / 8 + (t ^ 2 + 1) / 8) hZ
        (Zr_nonneg _ _)]
      · ring_nf
      · rw [congrArg (fun F : Submodule ℝ (Vec n) => (Module.finrank ℝ F : ℝ)) hEfix,
          finrank_sup_dir E u hune huE, norm_add_dir_sq y u t hu1 huy]
        push_cast; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]

end potential2


section global
variable {ρt : Vec n → ℝ} {a : ℝ}

def NTs (ρt : Vec n → ℝ) (h : Hist) (ω : Vec n) : Prop :=
  ∃ j, viol ρt h ((hE h).starProjection ω) j

/-- the state at time `k` is not yet terminal -/
def NT (ρt : Vec n → ℝ) (k : ℕ) (ω : Vec n) : Prop := NTs ρt (hist ρt k ω) ω

lemma yk_eq {k : ℕ} {ω ω' y : Vec n} (hh : hist ρt k ω' = hist ρt k ω)
    (hy : (hE (hist ρt k ω)).starProjection ω' = y) : yk ρt k ω' = y := by
  unfold yk; rw [proj_congr (congrArg hE hh)]; exact hy

lemma hist_succ_of_term {k : ℕ} {ω : Vec n} (hk : ¬ NT ρt k ω) :
    hist ρt (k + 1) ω = hist ρt k ω := by
  classical
  simp only [hist]
  unfold step
  rw [dif_neg (show ¬ ∃ j, viol ρt (hist ρt k ω) ((hE (hist ρt k ω)).starProjection ω) j from hk)]

lemma term_mono {k : ℕ} {ω : Vec n} (hk : ¬ NT ρt k ω) : ∀ m, k ≤ m →
    hist ρt m ω = hist ρt k ω ∧ ¬ NT ρt m ω := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨rfl, hk⟩
  | succ m _ ih =>
    have e := hist_succ_of_term ih.2
    refine ⟨e.trans ih.1, ?_⟩
    show ¬ NTs ρt (hist ρt (m + 1) ω) ω
    rw [e]; exact ih.2

lemma measurableSet_state (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (k : ℕ)
    (P : Hist → Set (Vec n)) (hP : ∀ h, MeasurableSet (P h)) :
    MeasurableSet {ω | yk ρt k ω ∈ P (hist ρt k ω)} := by
  have hmeas := measurable_state hm h0 k (fun h y => (P h).indicator (1 : Vec n → ℝ≥0∞) y)
    (fun h => measurable_one.indicator (hP h))
  convert hmeas (measurableSet_singleton 1) using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hω : yk ρt k ω ∈ P (hist ρt k ω)
  · simp [hω]
  · simp [hω]

lemma measurableSet_NT (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (k : ℕ) :
    MeasurableSet {ω : Vec n | NT ρt k ω} :=
  measurableSet_state hm h0 k (fun h => {y | ∃ j, viol ρt h y j}) fun h => by
    have : {y | ∃ j, viol ρt h y j} = ⋃ j, {y | viol ρt h y j} := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun j => (measurableSet_lt measurable_const
      (measurable_bulk_apply hm h0 h _ (measurableSet_testSet h j)) :
        MeasurableSet {y | viol ρt h y j})

lemma law_univ_le (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h : Hist) (y : Vec n) : law ρt h y Set.univ ≤ 1 := by
  by_cases hZ : Zl ρt h y = 0
  · rw [← lintegral_indicator_one MeasurableSet.univ,
      lintegral_law hm h0 h y _ (measurable_one.indicator MeasurableSet.univ)]
    simp [Zr, hZ]
  · rw [← lintegral_one]
    have := Zl_mul_lintegral_law hm h0 hle h y (fun _ => 1) measurable_const
    simp only [one_mul] at this
    rw [← Zl] at this
    exact ((ENNReal.mul_eq_left hZ (Zl_ne_top h0 hle h y)).1 this).le

lemma law_eq_zero (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h : Hist) (y : Vec n)
    (hZ : Zr ρt h y = 0) : law ρt h y = 0 := by
  ext S hS
  rw [← lintegral_indicator_one hS, lintegral_law hm h0 h y _ (measurable_one.indicator hS)]
  simp [hZ]

/-- states with vanishing normalizer have probability zero -/
lemma Zpos_ae (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (k : ℕ) :
    (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))
      {ω | Zr ρt (hist ρt k ω) (yk ρt k ω) = 0} = 0 := by
  have hB : MeasurableSet {ω : Vec n | Zr ρt (hist ρt k ω) (yk ρt k ω) = 0} :=
    measurableSet_state hm h0 k (fun h => {y | Zr ρt h y = 0})
      (fun h => measurableSet_eq_fun (measurable_Zr hm h) measurable_const)
  rw [← lintegral_indicator_one hB, tower (a := a) hm h0 hle h1 k _ (measurable_one.indicator hB)]
  refine (lintegral_congr fun ω => ?_).trans lintegral_zero
  rw [lintegral_indicator_one hB]
  by_cases hZ : Zr ρt (hist ρt k ω) (yk ρt k ω) = 0
  · rw [law_eq_zero hm h0 _ _ hZ]; rfl
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_hist hm h0 k ω] with ω' hω'
    show ¬ Zr ρt (hist ρt k ω') (yk ρt k ω') = 0
    rw [yk_eq hω'.1 hω'.2, hω'.1]; exact hZ

lemma Vp_nil (hm : Measurable ρt) (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) :
    Vp ρt a [] 0 = ENNReal.ofReal (Real.exp (a / 2)) := by
  have hP : ∀ g : Vec n, (hE (n := n) [])ᗮ.starProjection g = g := by
    intro g
    rw [proj_congr (show (hE (n := n) [])ᗮ = ⊤ by simp [hE]), Submodule.starProjection_top]
    rfl
  have hpsi : ∀ w : Vec n, psi ρt [] w = ρt w := fun w => by simp [psi, hC]
  have hZ : Zr ρt [] 0 = 1 := by
    simp only [Zr, Zl, hP, hpsi, zero_add, h1, ENNReal.toReal_one]
  have hfr : Module.finrank ℝ (hE (n := n) []) = 0 := Submodule.finrank_eq_zero.2 rfl
  rw [Vp, hZ, hfr]; simp

lemma pot_global (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (k : ℕ) :
    ∫⁻ ω, Vp ρt a (hist ρt (k + 1) ω) (yk ρt (k + 1) ω)
        ∂((gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))) +
      ENNReal.ofReal (1 / 20) *
        (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) {ω | NT ρt k ω} ≤
    ∫⁻ ω, Vp ρt a (hist ρt k ω) (yk ρt k ω)
        ∂((gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))) := by
  have hNT := measurableSet_NT hm h0 (ρt := ρt) k
  rw [tower (a := a) hm h0 hle h1 k _ (measurable_state hm h0 (k + 1) _
    (fun h => measurable_Vp hm h)), ← lintegral_indicator_one hNT,
    ← lintegral_const_mul _ (measurable_one.indicator hNT), ← lintegral_add_right _
      (g := fun ω => ENNReal.ofReal (1 / 20) * {ω | NT ρt k ω}.indicator 1 ω)
      (measurable_const.mul (measurable_one.indicator hNT))]
  refine lintegral_mono fun ω => ?_
  rw [lintegral_next_hist hm h0 k ω]
  by_cases hv : NT ρt k ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | NT ρt k ω} from hv), Pi.one_apply, mul_one]
    exact pot_state hm h0 hle _ _ (yk_mem k ω) hv
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | NT ρt k ω} from hv), mul_zero, add_zero,
      lintegral_next_term hm h0 _ (fun h => measurable_Vp hm h) _ _ (yk_mem k ω) hv]
    calc _ ≤ Vp ρt a (hist ρt k ω) (yk ρt k ω) * 1 :=
          mul_le_mul_right (law_univ_le hm h0 hle _ _) _
      _ = _ := mul_one _

lemma pot_sum (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (N : ℕ) :
    ∫⁻ ω, Vp ρt a (hist ρt N ω) (yk ρt N ω)
        ∂((gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))) +
      ENNReal.ofReal (1 / 20) * ∑ k ∈ Finset.range N,
        (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) {ω | NT ρt k ω} ≤
      ENNReal.ofReal (Real.exp (a / 2)) := by
  have hμ1 : (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have : ∀ ω : Vec n, Vp ρt a (hist ρt 0 ω) (yk ρt 0 ω) = ENNReal.ofReal (Real.exp (a / 2)) := by
      intro ω
      have : yk ρt 0 ω = 0 := by simp [yk, hist, hE]
      rw [this]; exact Vp_nil hm h1
    simp only [this, lintegral_const, hμ1, mul_one, le_refl]
  | succ N ih =>
    refine le_trans ?_ ih
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    have := pot_global hm h0 hle h1 N
    rw [add_right_comm]; exact add_le_add this le_rfl

lemma NT_antitone (k m : ℕ) (hkm : k ≤ m) : {ω : Vec n | NT ρt m ω} ⊆ {ω | NT ρt k ω} := by
  intro ω hω
  by_contra hk
  exact (term_mono hk m hkm).2 hω

lemma mu_NT_le (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (N : ℕ) :
    ENNReal.ofReal (1 / 20) * ((N : ℝ≥0∞) *
      (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) {ω | NT ρt N ω}) ≤
      ENNReal.ofReal (Real.exp (a / 2)) := by
  refine le_trans ?_ ((le_add_self).trans (pot_sum hm h0 hle h1 N))
  gcongr
  calc (N : ℝ≥0∞) * _ = ∑ k ∈ Finset.range N,
        (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) {ω | NT ρt N ω} := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ _ := Finset.sum_le_sum fun k hk =>
        measure_mono (NT_antitone k N (Finset.mem_range.1 hk).le)

lemma mu_NT_small (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N, (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) {ω | NT ρt N ω} < ε := by
  set μ := (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))
  by_contra hcon
  push Not at hcon
  have hC : ENNReal.ofReal (Real.exp (a / 2)) ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ENNReal.ofReal (Real.exp (a / 2)) < ENNReal.ofReal (1 / 20) * (N * ε) := by
    have hpos : ENNReal.ofReal (1 / 20) * ε ≠ 0 :=
      mul_ne_zero (by norm_num) hε.ne'
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hpos hC
    exact ⟨N, by rw [mul_left_comm]; exact hN⟩
  have := mu_NT_le hm h0 hle h1 N
  have h2 : ENNReal.ofReal (1 / 20) * (N * ε) ≤ ENNReal.ofReal (1 / 20) * (N * μ {ω | NT ρt N ω}) := by
    gcongr; exact hcon N
  exact absurd (hN.trans_le (h2.trans this)) (lt_irrefl _)

lemma mu_NT_all (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) :
    (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) {ω | ∀ k, NT ρt k ω} = 0 := by
  by_contra hne
  obtain ⟨N, hN⟩ := mu_NT_small hm h0 hle h1 _ (pos_iff_ne_zero.2 hne)
  exact absurd (lt_of_le_of_lt (measure_mono fun ω hω => (show ∀ k, NT ρt k ω from hω) N) hN) (lt_irrefl _)

end global


section final
variable {ρt : Vec n → ℝ} {a : ℝ}

open Classical in
noncomputable def hfin (ρt : Vec n → ℝ) (ω : Vec n) : Hist :=
  if hω : ∃ k, ¬ NT ρt k ω then hist ρt (Nat.find hω) ω else []

noncomputable def yfin (ρt : Vec n → ℝ) (ω : Vec n) : Vec n :=
  (hE (hfin ρt ω)).starProjection ω

lemma hfin_eq {k : ℕ} {ω : Vec n} (hk : ¬ NT ρt k ω) : hfin ρt ω = hist ρt k ω := by
  classical
  have hω : ∃ k, ¬ NT ρt k ω := ⟨k, hk⟩
  unfold hfin; rw [dif_pos hω]
  exact ((term_mono (Nat.find_spec hω) k (Nat.find_min' hω hk)).1).symm

lemma yfin_eq {k : ℕ} {ω : Vec n} (hk : ¬ NT ρt k ω) : yfin ρt ω = yk ρt k ω := by
  unfold yfin yk; rw [proj_congr (congrArg hE (hfin_eq hk))]

lemma measurableSet_hfin (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (h : Hist) :
    MeasurableSet {ω : Vec n | hfin ρt ω = h} := by
  classical
  have key : {ω : Vec n | hfin ρt ω = h} =
      (⋃ k, {ω | NT ρt k ω}ᶜ ∩ {ω | hist ρt k ω = h}) ∪
        ({ω | ∀ k, NT ρt k ω} ∩ {_ω | ([] : Hist) = h}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]
    constructor
    · intro he
      by_cases hω : ∃ k, ¬ NT ρt k ω
      · obtain ⟨k, hk⟩ := hω
        exact Or.inl ⟨k, hk, (hfin_eq hk).symm.trans he⟩
      · push Not at hω
        refine Or.inr ⟨hω, ?_⟩
        have : hfin ρt ω = [] := by
          unfold hfin; rw [dif_neg (by push Not; exact hω)]
        rw [← this, he]
    · rintro (⟨k, hk, he⟩ | ⟨hall, he⟩)
      · rw [hfin_eq hk, he]
      · unfold hfin; rw [dif_neg (by push Not; exact hall)]; exact he
  rw [key]
  refine (MeasurableSet.iUnion fun k => (measurableSet_NT hm h0 k).compl.inter
    (measurableSet_hist hm h0 k h)).union ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  have : {ω : Vec n | ∀ k, NT ρt k ω} = ⋂ k, {ω | NT ρt k ω} := by ext; simp
  rw [this]; exact MeasurableSet.iInter fun k => measurableSet_NT hm h0 k

lemma measurable_fin (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) {β : Type*} [MeasurableSpace β]
    (F : Hist → Vec n → β) (hF : ∀ h, Measurable (fun y => F h y)) :
    Measurable (fun ω => F (hfin ρt ω) (yfin ρt ω)) :=
  meas_piece (hfin ρt) (measurableSet_hfin hm h0) (fun h ω => F h ((hE h).starProjection ω))
    (fun h => (hF h).comp (ContinuousLinearMap.measurable _))

def goodSet (ρt : Vec n → ℝ) : Set (Vec n) :=
  {ω | (∃ k, ¬ NT ρt k ω) ∧ 0 < Zr ρt (hfin ρt ω) (yfin ρt ω)}

lemma measurableSet_goodSet (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) :
    MeasurableSet (goodSet ρt) := by
  refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const
    (measurable_fin hm h0 (fun h y => Zr ρt h y) (fun h => measurable_Zr hm h)))
  show MeasurableSet {ω : Vec n | ∃ k, ¬ NT ρt k ω}
  have : {ω : Vec n | ∃ k, ¬ NT ρt k ω} = ⋃ k, {ω | NT ρt k ω}ᶜ := by ext; simp
  rw [this]; exact MeasurableSet.iUnion fun k => (measurableSet_NT hm h0 k).compl

lemma mem_goodSet_iff {k : ℕ} {ω : Vec n} (hk : ¬ NT ρt k ω) :
    ω ∈ goodSet ρt ↔ 0 < Zr ρt (hist ρt k ω) (yk ρt k ω) := by
  unfold goodSet
  simp only [Set.mem_ofPred_eq, hfin_eq hk, yfin_eq hk]
  exact ⟨fun h => h.2, fun h => ⟨⟨k, hk⟩, h⟩⟩

lemma subGauss_prob (W : Submodule ℝ (Vec n)) : IsProbabilityMeasure (subGauss W) := by
  unfold subGauss
  exact Measure.isProbabilityMeasure_map (ContinuousLinearMap.measurable _).aemeasurable

lemma bulkLawOn_ae_mem (W : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) :
    ∀ᵐ z ∂(bulkLawOn W φ), z ∈ W := by
  unfold bulkLawOn
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  unfold subGauss
  have hW : MeasurableSet (W : Set (Vec n)) :=
    (Submodule.closed_of_finiteDimensional W).measurableSet
  show ∀ᵐ z ∂((gaussVec n).map W.starProjection), z ∈ (W : Set (Vec n))
  exact (ae_map_iff (p := fun z => z ∈ (W : Set (Vec n)))
    (ContinuousLinearMap.measurable _).aemeasurable hW).2
    (ae_of_all _ fun g => Submodule.starProjection_apply_mem _ _)

lemma bulk_univ (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h : Hist) (y : Vec n) (hZ : 0 < Zr ρt h y) : bulk ρt h y Set.univ = 1 := by
  rw [← lintegral_indicator_one MeasurableSet.univ,
    lintegral_bulk hm h0 h y _ (measurable_one.indicator MeasurableSet.univ)]
  simp only [Set.indicator_univ, Pi.one_apply, one_mul]
  rw [← Zl, ← ofReal_Zr h0 hle, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le),
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

lemma valid_state (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h : Hist) (y : Vec n) (hterm : ¬ ∃ j, viol ρt h y j) (hZ : 0 < Zr ρt h y) :
    IsSGDensityOn (hE h)ᗮ (phi ρt h y) (a - Real.log (Zr ρt h y)) 5 ∧
      0 ≤ a - Real.log (Zr ρt h y) := by
  have hb1 := bulk_univ hm h0 hle h y hZ
  have hZle : Zr ρt h y ≤ Real.exp a :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos a).le (Zl_le h0 hle h y)
  refine ⟨⟨measurable_phi hm h y, fun x => div_nonneg (psi_nonneg h0 h _) (Zr_nonneg h y),
    ?_, ae_of_all _ fun x => ?_, ?_⟩, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (f := phi ρt h y) (ae_of_all _ fun x =>
      div_nonneg (psi_nonneg h0 h _) (Zr_nonneg h y)) (measurable_phi hm h y).aestronglyMeasurable]
    have : ∫⁻ x, ENNReal.ofReal (phi ρt h y x) ∂(subGauss (hE h)ᗮ) = bulk ρt h y Set.univ := by
      rw [bulk, bulkLawOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [this, hb1, ENNReal.toReal_one]
  · unfold phi
    rw [Real.exp_sub, Real.exp_log hZ]
    exact div_le_div_of_nonneg_right (psi_le h0 hle h _) hZ.le
  · haveI : IsProbabilityMeasure (bulk ρt h y) := ⟨hb1⟩
    exact sg_of_tests (hE h) (bulk ρt h y) (bulkLawOn_ae_mem _ _)
      (fun j => not_lt.1 fun hlt => hterm ⟨j, hlt⟩)
  · have := Real.log_le_log hZ hZle
    rw [Real.log_exp] at this; linarith

lemma valid_fallback :
    IsSGDensityOn (⊤ : Submodule ℝ (Vec n))ᗮ (fun _ => 1) 0 5 := by
  haveI := subGauss_prob (n := n) (⊤ : Submodule ℝ (Vec n))ᗮ
  haveI := subGauss_prob (n := n) (⊥ : Submodule ℝ (Vec n))
  have hbl : bulkLawOn (⊤ : Submodule ℝ (Vec n))ᗮ (fun _ => 1) = subGauss (⊤ : Submodule ℝ (Vec n))ᗮ := by
    unfold bulkLawOn; simp
  refine ⟨measurable_const, fun _ => zero_le_one, by simp, ae_of_all _ fun _ => by simp, ?_⟩
  rw [hbl]
  refine sg_of_tests ⊤ _ ?_ fun j => ?_
  · have := bulkLawOn_ae_mem (n := n) (⊤ : Submodule ℝ (Vec n))ᗮ (fun _ => 1)
    rwa [hbl] at this
  · have hd : dirOf (⊤ : Submodule ℝ (Vec n)) j = 0 := by
      unfold dirOf
      rw [proj_congr (Submodule.top_orthogonal_eq_bot (𝕜 := ℝ) (E := Vec n)),
        Submodule.starProjection_bot]
      simp
    have : {z : Vec n | thr j ≤ |⟪dirOf (⊤ : Submodule ℝ (Vec n)) j, z⟫|} = ∅ := by
      ext z; simp [hd, not_le.2 (thr_pos j)]
    rw [this, measure_empty]; exact bot_le

end final


section assembly
variable {ρt : Vec n → ℝ} {a : ℝ}

lemma fallback_le_one (S : Set (Vec n)) :
    componentLaw (⊤ : Submodule ℝ (Vec n)) 0 (fun _ => 1) S ≤ 1 := by
  haveI := subGauss_prob (n := n) (⊤ : Submodule ℝ (Vec n))ᗮ
  have hbl : bulkLawOn (⊤ : Submodule ℝ (Vec n))ᗮ (fun _ => 1) =
      subGauss (⊤ : Submodule ℝ (Vec n))ᗮ := by
    unfold bulkLawOn; simp
  unfold componentLaw
  rw [hbl]
  haveI : IsProbabilityMeasure ((subGauss (⊤ : Submodule ℝ (Vec n))ᗮ).map
      (fun z : Vec n => (0 : Vec n) + z)) :=
    Measure.isProbabilityMeasure_map (measurable_const_add 0).aemeasurable
  exact prob_le_one

open Classical in
/-- the law of the final component (with a fallback on a null set) -/
noncomputable def Lf (ρt : Vec n → ℝ) (S : Set (Vec n)) (ω : Vec n) : ℝ≥0∞ :=
  if ω ∈ goodSet ρt then law ρt (hfin ρt ω) (yfin ρt ω) S
  else componentLaw (⊤ : Submodule ℝ (Vec n)) 0 (fun _ => 1) S

lemma Lf_le_one (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (S : Set (Vec n)) (ω : Vec n) : Lf ρt S ω ≤ 1 := by
  unfold Lf; split_ifs
  · exact (measure_mono (Set.subset_univ _)).trans (law_univ_le hm h0 hle _ _)
  · exact fallback_le_one S

lemma Lf_eq {k : ℕ} {ω : Vec n} (hk : ¬ NT ρt k ω) (hZ : 0 < Zr ρt (hist ρt k ω) (yk ρt k ω))
    (S : Set (Vec n)) : Lf ρt S ω = law ρt (hist ρt k ω) (yk ρt k ω) S := by
  unfold Lf
  rw [if_pos ((mem_goodSet_iff hk).2 hZ), hfin_eq hk, yfin_eq hk]

lemma measurable_Lf (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (S : Set (Vec n))
    (hS : MeasurableSet S) : Measurable (Lf ρt S) := by
  classical
  unfold Lf
  refine Measurable.ite (measurableSet_goodSet hm h0) ?_ measurable_const
  refine measurable_fin hm h0 (fun h y => law ρt h y S) fun h => ?_
  have : (fun y => law ρt h y S) = fun y => ∫⁻ z, S.indicator 1 z ∂(law ρt h y) := by
    funext y; rw [lintegral_indicator_one hS]
  rw [this]; exact measurable_lintegral_law hm h0 h _ (measurable_one.indicator hS)

lemma mixture (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (S : Set (Vec n)) (hS : MeasurableSet S) :
    (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) S =
      ∫⁻ ω, Lf ρt S ω ∂((gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))) := by
  set μ := (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) with hμ
  have hlawk : ∀ k, μ S = ∫⁻ ω, law ρt (hist ρt k ω) (yk ρt k ω) S ∂μ := by
    intro k
    rw [← lintegral_indicator_one hS, tower (a := a) hm h0 hle h1 k _ (measurable_one.indicator hS)]
    simp_rw [lintegral_indicator_one hS]
    rfl
  have hmk : ∀ k, Measurable (fun ω => law ρt (hist ρt k ω) (yk ρt k ω) S) := by
    intro k
    refine measurable_state hm h0 k (fun h y => law ρt h y S) fun h => ?_
    have : (fun y => law ρt h y S) = fun y => ∫⁻ z, S.indicator 1 z ∂(law ρt h y) := by
      funext y; rw [lintegral_indicator_one hS]
    rw [this]; exact measurable_lintegral_law hm h0 h _ (measurable_one.indicator hS)
  have hZ0 : ∀ k, MeasurableSet {ω : Vec n | Zr ρt (hist ρt k ω) (yk ρt k ω) = 0} := fun k =>
    measurableSet_state hm h0 k (fun h => {y | Zr ρt h y = 0})
      (fun h => measurableSet_eq_fun (measurable_Zr hm h) measurable_const)
  -- two inequalities with error μ(NT k)
  have hA : ∀ k, μ S ≤ ∫⁻ ω, Lf ρt S ω ∂μ + μ {ω | NT ρt k ω} := by
    intro k
    have hNT := measurableSet_NT hm h0 (ρt := ρt) k
    rw [hlawk k, ← lintegral_indicator_one hNT, ← lintegral_add_right _ (measurable_one.indicator hNT)]
    refine lintegral_mono fun ω => ?_
    by_cases hk : NT ρt k ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | NT ρt k ω} from hk), Pi.one_apply]
      exact ((measure_mono (Set.subset_univ _)).trans (law_univ_le hm h0 hle _ _)).trans le_add_self
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | NT ρt k ω} from hk), add_zero]
      by_cases hZ : Zr ρt (hist ρt k ω) (yk ρt k ω) = 0
      · rw [law_eq_zero hm h0 _ _ hZ]; exact bot_le
      · rw [Lf_eq hk (lt_of_le_of_ne (Zr_nonneg _ _) (Ne.symm hZ))]
  have hB : ∀ k, ∫⁻ ω, Lf ρt S ω ∂μ ≤ μ S + μ {ω | NT ρt k ω} := by
    intro k
    have hNT := measurableSet_NT hm h0 (ρt := ρt) k
    have hnull : μ {ω | Zr ρt (hist ρt k ω) (yk ρt k ω) = 0} = 0 := Zpos_ae (a := a) hm h0 hle h1 k
    calc ∫⁻ ω, Lf ρt S ω ∂μ ≤ ∫⁻ ω, (law ρt (hist ρt k ω) (yk ρt k ω) S +
          {ω | NT ρt k ω}.indicator 1 ω) +
          {ω | Zr ρt (hist ρt k ω) (yk ρt k ω) = 0}.indicator 1 ω ∂μ := by
          refine lintegral_mono fun ω => ?_
          by_cases hk : NT ρt k ω
          · rw [Set.indicator_of_mem (show ω ∈ {ω | NT ρt k ω} from hk), Pi.one_apply]
            exact (Lf_le_one hm h0 hle S ω).trans (le_add_self.trans le_self_add)
          · by_cases hZ : Zr ρt (hist ρt k ω) (yk ρt k ω) = 0
            · rw [Set.indicator_of_mem (show ω ∈ {ω | Zr ρt (hist ρt k ω) (yk ρt k ω) = 0}
                from hZ), Pi.one_apply]
              exact (Lf_le_one hm h0 hle S ω).trans le_add_self
            · rw [Lf_eq hk (lt_of_le_of_ne (Zr_nonneg _ _) (Ne.symm hZ))]
              exact le_self_add.trans le_self_add
      _ = μ S + μ {ω | NT ρt k ω} + μ {ω | Zr ρt (hist ρt k ω) (yk ρt k ω) = 0} := by
          rw [lintegral_add_right _ (measurable_one.indicator (hZ0 k)),
            lintegral_add_right _ (measurable_one.indicator hNT), ← hlawk k,
            lintegral_indicator_one hNT, lintegral_indicator_one (hZ0 k)]
      _ = μ S + μ {ω | NT ρt k ω} := by rw [hnull, add_zero]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  · obtain ⟨N, hN⟩ := mu_NT_small (a := a) hm h0 hle h1 ε (by exact_mod_cast hε)
    exact (hA N).trans (add_le_add le_rfl hN.le)
  · obtain ⟨N, hN⟩ := mu_NT_small (a := a) hm h0 hle h1 ε (by exact_mod_cast hε)
    exact (hB N).trans (add_le_add le_rfl hN.le)

lemma exp_bound (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x) (hle : ∀ x, ρt x ≤ Real.exp a)
    (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1) (F : Vec n → ℝ≥0∞) (hF : Measurable F)
    (hFV : ∀ k ω, ¬ NT ρt k ω → 0 < Zr ρt (hist ρt k ω) (yk ρt k ω) →
      F ω ≤ Vp ρt a (hist ρt k ω) (yk ρt k ω)) :
    ∫⁻ ω, F ω ∂((gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x))) ≤
      ENNReal.ofReal (Real.exp (a / 2)) := by
  set μ := (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) with hμ
  set A : ℕ → Set (Vec n) := fun k => {ω | NT ρt k ω}ᶜ with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => (measurableSet_NT hm h0 k).compl
  have hmono : Monotone A := by
    intro k m hkm ω hω
    exact fun h => hω (NT_antitone k m hkm h)
  have hU : μ (⋃ k, A k)ᶜ = 0 := by
    have : (⋃ k, A k)ᶜ = {ω | ∀ k, NT ρt k ω} := by ext; simp [hA]
    rw [this]; exact mu_NT_all (a := a) hm h0 hle h1
  rw [← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.2 hU),
    ← withDensity_apply _ (MeasurableSet.iUnion hAm), hmono.measure_iUnion]
  refine iSup_le fun k => ?_
  rw [withDensity_apply _ (hAm k), ← lintegral_indicator (hAm k)]
  have hnull := Zpos_ae (a := a) hm h0 hle h1 k
  rw [measure_eq_zero_iff_ae_notMem] at hnull
  calc ∫⁻ ω, (A k).indicator F ω ∂μ ≤ ∫⁻ ω, Vp ρt a (hist ρt k ω) (yk ρt k ω) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hnull] with ω hω
        by_cases hk : ω ∈ A k
        · rw [Set.indicator_of_mem hk]
          exact hFV k ω hk (lt_of_le_of_ne (Zr_nonneg _ _) (Ne.symm hω))
        · rw [Set.indicator_of_notMem hk]; exact bot_le
    _ ≤ _ := le_self_add.trans (pot_sum hm h0 hle h1 k)

end assembly


open Classical in
theorem main_core (n : ℕ) (ρt : Vec n → ℝ) (a : ℝ) (hm : Measurable ρt) (h0 : ∀ x, 0 ≤ ρt x)
    (hle : ∀ x, ρt x ≤ Real.exp a) (h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1)
    (ha : 0 ≤ a) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (π : Measure Ω') (E : Ω' → Submodule ℝ (Vec n))
      (y : Ω' → Vec n) (φ : Ω' → Vec n → ℝ) (σ : Ω' → ℝ),
      IsProbabilityMeasure π ∧
      (∀ ω, y ω ∈ E ω ∧ IsSGDensityOn (E ω)ᗮ (φ ω) (σ ω) 5) ∧
      (∀ S : Set (Vec n), MeasurableSet S →
        Measurable (fun ω => componentLaw (E ω) (y ω) (φ ω) S)) ∧
      (∀ S : Set (Vec n), MeasurableSet S →
        (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) S =
          ∫⁻ ω, componentLaw (E ω) (y ω) (φ ω) S ∂π) ∧
      Measurable (fun ω => σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) / 8)) ∂π ≤
        ENNReal.ofReal (Real.exp (a / 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        π {ω | 4 * a + 8 * t < σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-t))) ∧
      ∀ u : ℝ, 1 ≤ u →
        eLpNorm (fun ω => σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) (ENNReal.ofReal u) π ≤
          ENNReal.ofReal (4 * a + 8 * u) := by
  set μ := (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) with hμ
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
  set G := goodSet ρt with hG
  let Ef : Vec n → Submodule ℝ (Vec n) := fun ω => if ω ∈ G then hE (hfin ρt ω) else ⊤
  let yf : Vec n → Vec n := fun ω => if ω ∈ G then yfin ρt ω else 0
  let φf : Vec n → Vec n → ℝ := fun ω =>
    if ω ∈ G then phi ρt (hfin ρt ω) (yfin ρt ω) else fun _ => 1
  let σf : Vec n → ℝ := fun ω =>
    if ω ∈ G then a - Real.log (Zr ρt (hfin ρt ω) (yfin ρt ω)) else 0
  have hlaw : ∀ S ω, componentLaw (Ef ω) (yf ω) (φf ω) S = Lf ρt S ω := by
    intro S ω; simp only [Ef, yf, φf, Lf, hG]; split_ifs <;> rfl
  have hterm : ∀ ω, ω ∈ G → ¬ ∃ j, viol ρt (hfin ρt ω) (yfin ρt ω) j := by
    intro ω hω
    obtain ⟨k, hk⟩ := hω.1
    rw [hfin_eq hk, yfin_eq hk]; exact hk
  have hvalid : ∀ ω, ω ∈ G →
      IsSGDensityOn (hE (hfin ρt ω))ᗮ (phi ρt (hfin ρt ω) (yfin ρt ω))
        (a - Real.log (Zr ρt (hfin ρt ω) (yfin ρt ω))) 5 ∧
      0 ≤ a - Real.log (Zr ρt (hfin ρt ω) (yfin ρt ω)) :=
    fun ω hω => valid_state hm h0 hle _ _ (hterm ω hω) hω.2
  let c : Vec n → ℝ := fun ω => σf ω + ‖yf ω‖ ^ 2 + (Module.finrank ℝ (Ef ω) : ℝ)
  have hcform : c = fun ω => if ω ∈ G then
      (a - Real.log (Zr ρt (hfin ρt ω) (yfin ρt ω))) + ‖yfin ρt ω‖ ^ 2 +
        (Module.finrank ℝ (hE (n := n) (hfin ρt ω)) : ℝ)
      else 0 + ‖(0 : Vec n)‖ ^ 2 + (Module.finrank ℝ (⊤ : Submodule ℝ (Vec n)) : ℝ) := by
    funext ω; by_cases hω : ω ∈ G
    · simp only [c, σf, yf, hω, ↓reduceIte]; rw [show Ef ω = hE (hfin ρt ω) from if_pos hω]
    · simp only [c, σf, yf, hω, ↓reduceIte]; rw [show Ef ω = ⊤ from if_neg hω]
  have hcm : Measurable c := by
    rw [hcform]
    refine Measurable.ite (measurableSet_goodSet hm h0) ?_ measurable_const
    refine measurable_fin hm h0 (fun h y => (a - Real.log (Zr ρt h y)) + ‖y‖ ^ 2 +
      (Module.finrank ℝ (hE (n := n) h) : ℝ)) fun h => ?_
    have := measurable_Zr hm h
    fun_prop
  have hc0 : ∀ ω, 0 ≤ c ω := by
    intro ω; rw [hcform]; dsimp only
    split_ifs with hω
    · have := (hvalid ω hω).2; positivity
    · positivity
  have hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (c ω / 8)) ∂μ ≤ ENNReal.ofReal (Real.exp (a / 2)) := by
    refine exp_bound hm h0 hle h1 _ (hcm.div_const 8).exp.ennreal_ofReal ?_
    intro k ω hk hZ
    have hω : ω ∈ G := (mem_goodSet_iff hk).2 hZ
    rw [hcform]; dsimp only; rw [if_pos hω]
    have hσ := (hvalid ω hω).2
    rw [hfin_eq hk, yfin_eq hk] at hσ ⊢
    unfold Vp
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    linarith
  obtain ⟨htail, hmom⟩ := cost_bounds μ c hcm hc0 a ha hexp
  refine ⟨Vec n, inferInstance, μ, Ef, yf, φf, σf, hprob, ?_, ?_, ?_, hcm, hexp, htail, hmom⟩
  · intro ω
    by_cases hω : ω ∈ G
    · simp only [Ef, yf, φf, σf, if_pos hω]
      exact ⟨Submodule.starProjection_apply_mem _ _, (hvalid ω hω).1⟩
    · simp only [Ef, yf, φf, σf, if_neg hω]
      exact ⟨Submodule.zero_mem _, valid_fallback⟩
  · intro S hS
    simp_rw [hlaw]; exact measurable_Lf hm h0 S hS
  · intro S hS
    simp_rw [hlaw]; exact mixture hm h0 hle h1 S hS

end VSPSqrt.T52Aux

open VSPSqrt MeasureTheory ProbabilityTheory Complex in
theorem solution (n : ℕ) (ρ : Vec n → ℝ) (a : ℝ) (hρm : Measurable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x ∂(gaussVec n) = 1)
    (hρa : ∀ᵐ x ∂(gaussVec n), ρ x ≤ Real.exp a) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (π : Measure Ω') (E : Ω' → Submodule ℝ (Vec n))
      (y : Ω' → Vec n) (φ : Ω' → Vec n → ℝ) (σ : Ω' → ℝ),
      IsProbabilityMeasure π ∧
      (∀ ω, y ω ∈ E ω ∧ IsSGDensityOn (E ω)ᗮ (φ ω) (σ ω) 5) ∧
      (∀ S : Set (Vec n), MeasurableSet S →
        Measurable (fun ω => componentLaw (E ω) (y ω) (φ ω) S)) ∧
      (∀ S : Set (Vec n), MeasurableSet S →
        (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρ x)) S =
          ∫⁻ ω, componentLaw (E ω) (y ω) (φ ω) S ∂π) ∧
      Measurable (fun ω => σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) / 8)) ∂π ≤
        ENNReal.ofReal (Real.exp (a / 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        π {ω | 4 * a + 8 * t < σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-t))) ∧
      ∀ u : ℝ, 1 ≤ u →
        eLpNorm (fun ω => σ ω + ‖y ω‖ ^ 2 + (Module.finrank ℝ (E ω) : ℝ)) (ENNReal.ofReal u) π ≤
          ENNReal.ofReal (4 * a + 8 * u) := by
  set ρt : Vec n → ℝ := fun x => min (ρ x) (Real.exp a) with hρt
  have hm : Measurable ρt := hρm.min measurable_const
  have h0 : ∀ x, 0 ≤ ρt x := fun x => le_min (hρ0 x) (Real.exp_pos a).le
  have hle : ∀ x, ρt x ≤ Real.exp a := fun x => min_le_right _ _
  have hae : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[gaussVec n] fun x => ENNReal.ofReal (ρt x) := by
    filter_upwards [hρa] with x hx
    simp only [hρt, min_eq_left hx]
  have hint : Integrable ρ (gaussVec n) :=
    Integrable.of_integral_ne_zero (by rw [hρ1]; norm_num)
  have h1' : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(gaussVec n) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hρ0), hρ1, ENNReal.ofReal_one]
  have h1 : ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n) = 1 := (lintegral_congr_ae hae).symm.trans h1'
  have ha : 0 ≤ a := by
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp a) := by
      rw [← h1]
      calc ∫⁻ x, ENNReal.ofReal (ρt x) ∂(gaussVec n)
          ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp a) ∂(gaussVec n) :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)
        _ = ENNReal.ofReal (Real.exp a) := by simp
    have h3 : (1 : ℝ) ≤ Real.exp a := by
      rw [← ENNReal.ofReal_one] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos a).le).1 h2
    exact Real.one_le_exp_iff.1 h3
  have hμ : (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρ x)) =
      (gaussVec n).withDensity (fun x => ENNReal.ofReal (ρt x)) := withDensity_congr_ae hae
  rw [hμ]
  exact VSPSqrt.T52Aux.main_core n ρt a hm h0 hle h1 ha
