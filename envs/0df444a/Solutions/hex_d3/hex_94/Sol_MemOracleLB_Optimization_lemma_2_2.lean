-- Prove2me | solution 1 for MemOracleLB.Optimization.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:17:29.953632+00:00
-- url     : https://prove2.me/submissions/cc7452ce-f350-4025-8bcb-ac5ab7982426

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability
import Theorems.hex_90.hex_59.Thm_OAI_GaussianPropeller_Stein_integration_by_parts
import Theorems.hex_69.hex_e0.Thm_DonskerVaradhan_integral_sub_klDiv_le_log_integral_exp

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace MemOracleLB.Optimization.BL

section Rot
variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

lemma prod_map_toLp :
    ((stdGaussian V).prod (stdGaussian V)).map (WithLp.toLp 2) =
      stdGaussian (WithLp 2 (V × V)) := by
  apply Measure.ext_of_charFun
  funext t
  have h : ‖t‖ ^ 2 = ‖(WithLp.ofLp t).1‖ ^ 2 + ‖(WithLp.ofLp t).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  rw [show -((‖t‖ : ℂ)) ^ 2 / 2 = -(((‖t‖ ^ 2 : ℝ)) : ℂ) / 2 by push_cast; ring, h]
  push_cast; ring

/-- the rotation map on pairs -/
noncomputable def rotFun (θ : ℝ) (p : V × V) : V × V :=
  (Real.cos θ • p.1 + Real.sin θ • p.2, -(Real.sin θ • p.1) + Real.cos θ • p.2)

lemma rotFun_rotFun (θ : ℝ) (p : V × V) : rotFun (-θ) (rotFun θ p) = p := by
  have h := Real.sin_sq_add_cos_sq θ
  obtain ⟨x, y⟩ := p
  simp only [rotFun, Real.cos_neg, Real.sin_neg, Prod.mk.injEq]
  constructor
  · rw [show Real.cos θ • (Real.cos θ • x + Real.sin θ • y) +
        -Real.sin θ • (-(Real.sin θ • x) + Real.cos θ • y)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) • x by module, h, one_smul]
  · rw [show -(-Real.sin θ • (Real.cos θ • x + Real.sin θ • y)) +
        Real.cos θ • (-(Real.sin θ • x) + Real.cos θ • y)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) • y by module, h, one_smul]

lemma norm_sq_rot (θ : ℝ) (x y : V) :
    ‖Real.cos θ • x + Real.sin θ • y‖ ^ 2 + ‖-(Real.sin θ • x) + Real.cos θ • y‖ ^ 2
      = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x y]
  linear_combination (inner ℝ x x + inner ℝ y y) * h

noncomputable def rotLin (θ : ℝ) : WithLp 2 (V × V) →ₗ[ℝ] WithLp 2 (V × V) where
  toFun p := WithLp.toLp 2 (rotFun θ (WithLp.ofLp p))
  map_add' p q := by
    apply WithLp.ofLp_injective
    simp only [rotFun, WithLp.ofLp_add, WithLp.ofLp_toLp, Prod.fst_add, Prod.snd_add,
      Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> module
  map_smul' r p := by
    apply WithLp.ofLp_injective
    simp only [rotFun, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_fst, Prod.smul_snd,
      RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq]
    constructor <;> module

noncomputable def rotIsom (θ : ℝ) : WithLp 2 (V × V) →ₗᵢ[ℝ] WithLp 2 (V × V) where
  toLinearMap := rotLin θ
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    exact norm_sq_rot θ _ _

noncomputable def rotIso (θ : ℝ) : WithLp 2 (V × V) ≃ₗᵢ[ℝ] WithLp 2 (V × V) :=
  LinearIsometryEquiv.ofSurjective (rotIsom θ) (fun p =>
    ⟨WithLp.toLp 2 (rotFun (-θ) (WithLp.ofLp p)), by
      have := rotFun_rotFun (-θ) (WithLp.ofLp p)
      simp only [neg_neg] at this
      change WithLp.toLp 2 (rotFun θ (rotFun (-θ) (WithLp.ofLp p))) = p
      rw [this]⟩)

lemma rotIso_apply (θ : ℝ) (p : V × V) :
    rotIso θ (WithLp.toLp 2 p) = WithLp.toLp 2 (rotFun θ p) := rfl

lemma measurable_rotFun (θ : ℝ) : Measurable (rotFun (d := d) θ) := by
  unfold rotFun; fun_prop

lemma map_rotFun (θ : ℝ) :
    ((stdGaussian V).prod (stdGaussian V)).map (rotFun θ) =
      (stdGaussian V).prod (stdGaussian V) := by
  apply (MeasurableEquiv.toLp 2 (V × V)).map_measurableEquiv_injective
  rw [Measure.map_map (MeasurableEquiv.toLp 2 (V × V)).measurable (measurable_rotFun θ)]
  have h1 : (MeasurableEquiv.toLp 2 (V × V)) ∘ rotFun θ =
      (rotIso θ) ∘ (MeasurableEquiv.toLp 2 (V × V)) := by
    funext p; rfl
  rw [h1, ← Measure.map_map (rotIso θ).continuous.measurable
    (MeasurableEquiv.toLp 2 (V × V)).measurable, MeasurableEquiv.coe_toLp, prod_map_toLp,
    stdGaussian_map]

noncomputable def rotEquiv (θ : ℝ) : (V × V) ≃ᵐ (V × V) where
  toFun := rotFun θ
  invFun := rotFun (-θ)
  left_inv p := rotFun_rotFun θ p
  right_inv p := by simpa using rotFun_rotFun (-θ) p
  measurable_toFun := measurable_rotFun θ
  measurable_invFun := measurable_rotFun (-θ)

/-- rotation invariance of the pair of independent standard Gaussians -/
lemma integral_rot (θ : ℝ) (Φ : V × V → ℝ) :
    ∫ p, Φ (rotFun θ p) ∂((stdGaussian V).prod (stdGaussian V)) =
      ∫ p, Φ p ∂((stdGaussian V).prod (stdGaussian V)) := by
  have := integral_map_equiv (rotEquiv (d := d) θ) Φ
    (μ := (stdGaussian V).prod (stdGaussian V))
  have h2 : ⇑(rotEquiv (d := d) θ) = rotFun θ := rfl
  rw [h2, map_rotFun] at this
  exact this.symm

end Rot
end MemOracleLB.Optimization.BL


open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace MemOracleLB.Optimization.BL

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin d))

lemma integrable_norm_gauss : Integrable (fun y : V => ‖y‖) γ :=
  (IsGaussian.integrable_id (μ := γ)).norm

noncomputable def mom1 (d : ℕ) : ℝ := ∫ y, ‖y‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

lemma mom1_nonneg : 0 ≤ mom1 d := integral_nonneg fun _ => norm_nonneg _

noncomputable def U (f : V → ℝ) (θ : ℝ) (x : V) : ℝ :=
  ∫ y, f (Real.cos θ • x + Real.sin θ • y) ∂γ
noncomputable def Gint (g : V → V) (θ : ℝ) (x : V) : V :=
  ∫ y, g (Real.cos θ • x + Real.sin θ • y) ∂γ
noncomputable def Ut (g : V → V) (θ : ℝ) (x : V) : ℝ :=
  ∫ y, ⟪g (Real.cos θ • x + Real.sin θ • y), -(Real.sin θ • x) + Real.cos θ • y⟫ ∂γ

lemma integrable_bdd_comp {f : V → ℝ} {B : ℝ} (hfc : Continuous f) (hB : ∀ x, |f x| ≤ B)
    (θ : ℝ) (x : V) : Integrable (fun y => f (Real.cos θ • x + Real.sin θ • y)) γ :=
  Integrable.of_bound (hfc.comp (by fun_prop)).aestronglyMeasurable B
    (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hB _)

lemma integrable_bdd_compV {g : V → V} {C : ℝ} (hg : Continuous g) (hC : ∀ x, ‖g x‖ ≤ C)
    (θ : ℝ) (x : V) : Integrable (fun y => g (Real.cos θ • x + Real.sin θ • y)) γ :=
  Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable C
    (ae_of_all _ fun y => hC _)

lemma norm_rot_le (θ : ℝ) (x y : V) : ‖-(Real.sin θ • x) + Real.cos θ • y‖ ≤ ‖x‖ + ‖y‖ := by
  calc ‖-(Real.sin θ • x) + Real.cos θ • y‖ ≤ ‖Real.sin θ • x‖ + ‖Real.cos θ • y‖ := by
        simpa using norm_add_le (-(Real.sin θ • x)) (Real.cos θ • y)
    _ ≤ ‖x‖ + ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)
        · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)

section
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B C : ℝ}

lemma hasFDerivAt_U (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hg : Continuous g)
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, ‖g x‖ ≤ C) (θ : ℝ) (x₀ : V) :
    HasFDerivAt (U f θ) (innerSL ℝ (Real.cos θ • Gint g θ x₀)) x₀ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := γ) (s := Set.univ)
    (F := fun x y => f (Real.cos θ • x + Real.sin θ • y))
    (F' := fun x y => innerSL ℝ (Real.cos θ • g (Real.cos θ • x + Real.sin θ • y)))
    (bound := fun _ => |Real.cos θ| * C) (x₀ := x₀) Filter.univ_mem
    (Eventually.of_forall fun x => (hfc.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_bdd_comp hfc hB θ x₀)
    ((innerSL ℝ).continuous.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun y x _ => by
      rw [innerSL_apply_norm, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
    (integrable_const _)
    (ae_of_all _ fun y x _ => by
      have hl : HasFDerivAt (fun x : V => Real.cos θ • x + Real.sin θ • y)
          (Real.cos θ • ContinuousLinearMap.id ℝ V) x :=
        (Real.cos θ • ContinuousLinearMap.id ℝ V).hasFDerivAt.add_const _
      have := (hf (Real.cos θ • x + Real.sin θ • y)).comp x hl
      refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_smul_right])
  have hint : Integrable (fun a => Real.cos θ • g (Real.cos θ • x₀ + Real.sin θ • a)) γ :=
    Integrable.smul (Real.cos θ) (integrable_bdd_compV hg hC θ x₀)
  have e : ∫ a, innerSL ℝ (Real.cos θ • g (Real.cos θ • x₀ + Real.sin θ • a)) ∂γ =
      innerSL ℝ (Real.cos θ • Gint g θ x₀) := by
    rw [ContinuousLinearMap.integral_comp_comm _ hint, integral_smul]; rfl
  rw [e] at key
  exact key

lemma continuous_Gint (hg : Continuous g) (hC : ∀ x, ‖g x‖ ≤ C) (θ : ℝ) :
    Continuous (Gint g θ) := by
  unfold Gint
  exact continuous_of_dominated (bound := fun _ => C)
    (fun x => (hg.comp (by fun_prop)).aestronglyMeasurable)
    (fun x => ae_of_all _ fun y => hC _) (integrable_const _)
    (ae_of_all _ fun y => hg.comp (by fun_prop))

lemma norm_Gint_le (hg : Continuous g) (hC : ∀ x, ‖g x‖ ≤ C) (θ : ℝ) (x : V) :
    ‖Gint g θ x‖ ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := γ)
    (f := fun y => g (Real.cos θ • x + Real.sin θ • y)) (C := C) (ae_of_all _ fun y => hC _)
  simpa [Gint] using this

lemma C_nonneg (hC : ∀ x, ‖g x‖ ≤ C) : 0 ≤ C := (norm_nonneg _).trans (hC 0)

lemma hasDerivAt_U_theta (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hg : Continuous g)
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, ‖g x‖ ≤ C) (x : V) (θ₀ : ℝ) :
    HasDerivAt (fun θ => U f θ x) (Ut g θ₀ x) θ₀ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hC0 := C_nonneg hC
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (s := Set.univ) (x₀ := θ₀)
    (F := fun θ y => f (Real.cos θ • x + Real.sin θ • y))
    (F' := fun θ y => ⟪g (Real.cos θ • x + Real.sin θ • y), -(Real.sin θ • x) + Real.cos θ • y⟫)
    (bound := fun y => C * (‖x‖ + ‖y‖)) Filter.univ_mem
    (Eventually.of_forall fun θ => (hfc.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_bdd_comp hfc hB θ₀ x)
    (by
      have : Continuous fun y : V =>
          ⟪g (Real.cos θ₀ • x + Real.sin θ₀ • y), -(Real.sin θ₀ • x) + Real.cos θ₀ • y⟫ := by
        fun_prop
      exact this.aestronglyMeasurable)
    (ae_of_all _ fun y θ _ => by
      rw [Real.norm_eq_abs]
      calc _ ≤ ‖g (Real.cos θ • x + Real.sin θ • y)‖ * ‖-(Real.sin θ • x) + Real.cos θ • y‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ C * (‖x‖ + ‖y‖) := mul_le_mul (hC _) (norm_rot_le θ x y) (norm_nonneg _) hC0)
    ((integrable_const ‖x‖).add integrable_norm_gauss |>.const_mul C)
    (ae_of_all _ fun y θ _ => by
      have h0 := ((Real.hasDerivAt_cos θ).smul_const x).add ((Real.hasDerivAt_sin θ).smul_const y)
      have h1 : HasDerivAt (fun θ : ℝ => Real.cos θ • x + Real.sin θ • y)
          (-(Real.sin θ • x) + Real.cos θ • y) θ := by
        rw [neg_smul] at h0; exact h0
      have := (hf _).comp_hasDerivAt θ h1
      exact this.congr_deriv (by simp only [innerSL_apply_apply]))
  exact this.2

lemma U_zero (f : V → ℝ) (x : V) : U f 0 x = f x := by
  simp [U]

lemma U_pi_div_two (f : V → ℝ) (x : V) : U f (Real.pi / 2) x = ∫ y, f y ∂γ := by
  simp [U]

lemma U_le (hfc : Continuous f) (hB : ∀ x, |f x| ≤ B) (θ : ℝ) (x : V) {b : ℝ}
    (hb : ∀ x, f x ≤ b) : U f θ x ≤ b := by
  unfold U
  calc _ ≤ ∫ _, b ∂γ := integral_mono (integrable_bdd_comp hfc hB θ x) (integrable_const _)
          (fun y => hb _)
    _ = b := by simp

lemma le_U (hfc : Continuous f) (hB : ∀ x, |f x| ≤ B) (θ : ℝ) (x : V) {a : ℝ}
    (ha : ∀ x, a ≤ f x) : a ≤ U f θ x := by
  unfold U
  calc a = ∫ _, a ∂γ := by simp
    _ ≤ _ := integral_mono (integrable_const _) (integrable_bdd_comp hfc hB θ x) (fun y => ha _)

lemma abs_Ut_le (hg : Continuous g) (hC : ∀ x, ‖g x‖ ≤ C) (θ : ℝ) (x : V) :
    |Ut g θ x| ≤ C * (‖x‖ + mom1 d) := by
  have hC0 := C_nonneg hC
  have hint : Integrable (fun y : V => C * (‖x‖ + ‖y‖)) γ :=
    ((integrable_const ‖x‖).add integrable_norm_gauss).const_mul C
  have := norm_integral_le_of_norm_le hint (f := fun y =>
      ⟪g (Real.cos θ • x + Real.sin θ • y), -(Real.sin θ • x) + Real.cos θ • y⟫)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      calc _ ≤ ‖g (Real.cos θ • x + Real.sin θ • y)‖ * ‖-(Real.sin θ • x) + Real.cos θ • y‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ C * (‖x‖ + ‖y‖) := mul_le_mul (hC _) (norm_rot_le θ x y) (norm_nonneg _) hC0)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const _) integrable_norm_gauss]
  simp [mom1]

lemma measurable_Ut (hg : Continuous g) (θ : ℝ) : StronglyMeasurable (Ut g θ) := by
  have hc : Continuous fun p : V × V =>
      ⟪g (Real.cos θ • p.1 + Real.sin θ • p.2), -(Real.sin θ • p.1) + Real.cos θ • p.2⟫ := by
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right' (ν := γ)

end
end MemOracleLB.Optimization.BL


open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace MemOracleLB.Optimization.BL

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin d))

lemma rot_inv_fst (θ : ℝ) (x y : V) :
    Real.cos θ • (Real.cos θ • x + Real.sin θ • y) -
      Real.sin θ • (-(Real.sin θ • x) + Real.cos θ • y) = x := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [show Real.cos θ • (Real.cos θ • x + Real.sin θ • y) -
      Real.sin θ • (-(Real.sin θ • x) + Real.cos θ • y) =
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) • x by module, h, one_smul]

lemma integrable_norm_fst_add_snd :
    Integrable (fun p : V × V => ‖p.1‖ + ‖p.2‖) ((γ).prod γ) :=
  (integrable_norm_gauss.comp_fst γ).add (integrable_norm_gauss.comp_snd γ)

theorem key_identity {g : V → V} {C : ℝ} (hg : Continuous g) (hC : ∀ x, ‖g x‖ ≤ C)
    {ψ : V → ℝ} {Gψ : V → V} {B' C' : ℝ}
    (hψ : ∀ x, HasFDerivAt ψ (innerSL ℝ (Gψ x)) x) (hGψ : Continuous Gψ)
    (hB' : ∀ x, |ψ x| ≤ B') (hC' : ∀ x, ‖Gψ x‖ ≤ C') (θ : ℝ) :
    ∫ x, ψ x * Ut g θ x ∂γ = -(Real.sin θ) * ∫ x, ⟪Gψ x, Gint g θ x⟫ ∂γ := by
  set c := Real.cos θ
  set s := Real.sin θ
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => (hψ x).continuousAt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B' := (abs_nonneg _).trans (hB' 0)
  have hC'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  -- step 1: to a product integral
  set Φ1 : V × V → ℝ := fun p => ψ p.1 * ⟪g (c • p.1 + s • p.2), -(s • p.1) + c • p.2⟫
  have hΦ1 : Integrable Φ1 ((γ).prod γ) := by
    refine (integrable_norm_fst_add_snd.const_mul (B' * C)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ψ p.1| * |⟪g (c • p.1 + s • p.2), -(s • p.1) + c • p.2⟫|
        ≤ B' * (C * (‖p.1‖ + ‖p.2‖)) := by
          gcongr
          · exact hB' _
          · calc _ ≤ ‖g (c • p.1 + s • p.2)‖ * ‖-(s • p.1) + c • p.2‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ C * (‖p.1‖ + ‖p.2‖) := mul_le_mul (hC _) (norm_rot_le θ _ _)
                  (norm_nonneg _) hC0
      _ = B' * C * (‖p.1‖ + ‖p.2‖) := by ring
  have e1 : ∫ x, ψ x * Ut g θ x ∂γ = ∫ p, Φ1 p ∂((γ).prod γ) := by
    rw [integral_prod _ hΦ1]
    congr 1; funext x
    simp only [Ut, Φ1]
    rw [integral_const_mul]
  -- step 2: rotate
  set Φ : V × V → ℝ := fun q => ψ (c • q.1 - s • q.2) * ⟪g q.1, q.2⟫
  have e2 : ∫ p, Φ1 p ∂((γ).prod γ) = ∫ q, Φ q ∂((γ).prod γ) := by
    rw [← integral_rot θ Φ]
    congr 1; funext p
    simp only [Φ1, Φ, rotFun]
    rw [rot_inv_fst]
  have hΦ : Integrable Φ ((γ).prod γ) := by
    refine ((integrable_norm_gauss.comp_snd γ).const_mul (B' * C)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ψ (c • p.1 - s • p.2)| * |⟪g p.1, p.2⟫| ≤ B' * (C * ‖p.2‖) := by
          gcongr
          · exact hB' _
          · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC _)
              (norm_nonneg _))
      _ = B' * C * ‖p.2‖ := by ring
  -- step 3: Stein in the second variable
  set Φ2 : V × V → ℝ := fun q => ⟪-s • Gψ (c • q.1 - s • q.2), g q.1⟫
  have e3 : ∫ q, Φ q ∂((γ).prod γ) = ∫ q, Φ2 q ∂((γ).prod γ) := by
    have hΦ2 : Integrable Φ2 ((γ).prod γ) := by
      refine (integrable_const (C' * C)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, norm_neg, Real.norm_eq_abs]
      calc |s| * ‖Gψ (c • p.1 - s • p.2)‖ * ‖g p.1‖ ≤ 1 * C' * C := by
            gcongr
            · exact Real.abs_sin_le_one θ
            · exact hC' _
            · exact hC _
        _ = C' * C := by ring
    rw [integral_prod _ hΦ, integral_prod _ hΦ2]
    congr 1; funext X
    have hH : ∀ Y : V, HasFDerivAt (fun Y => ψ (c • X - s • Y))
        (innerSL ℝ (-s • Gψ (c • X - s • Y))) Y := by
      intro Y
      have hl : HasFDerivAt (fun Y : V => c • X - s • Y) (-(s • ContinuousLinearMap.id ℝ V)) Y :=
        ((s • ContinuousLinearMap.id ℝ V).hasFDerivAt.const_sub (c • X))
      refine ((hψ _).comp Y hl).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
        neg_smul, inner_neg_left]
    have st := OAI.GaussianPropeller.Stein.integration_by_parts (ι := Fin d)
      (H := fun Y => ψ (c • X - s • Y)) (D := fun Y => innerSL ℝ (-s • Gψ (c • X - s • Y)))
      hH (by fun_prop) (B := B') (C := 1 * C') (fun Y => by simpa [Real.norm_eq_abs] using hB' _)
      (fun Y => by
        rw [innerSL_apply_norm, norm_smul, norm_neg, Real.norm_eq_abs]
        exact mul_le_mul (Real.abs_sin_le_one θ) (hC' _) (norm_nonneg _) zero_le_one)
      (g X)
    simp only [Φ, Φ2]
    rw [show (∫ Y, ψ (c • X - s • Y) * ⟪g X, Y⟫ ∂γ) = ∫ Y, ψ (c • X - s • Y) * ⟪g X, Y⟫ ∂γ from rfl,
      ← st]
    simp only [innerSL_apply_apply]
  -- step 4: rotate back
  set Φ3 : V × V → ℝ := fun p => ⟪-s • Gψ p.1, g (c • p.1 + s • p.2)⟫
  have e4 : ∫ q, Φ2 q ∂((γ).prod γ) = ∫ p, Φ3 p ∂((γ).prod γ) := by
    rw [← integral_rot θ Φ2]
    congr 1; funext p
    simp only [Φ2, Φ3, rotFun]
    rw [rot_inv_fst]
  have hΦ3 : Integrable Φ3 ((γ).prod γ) := by
    refine (integrable_const (C' * C)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    calc |s| * ‖Gψ p.1‖ * ‖g (c • p.1 + s • p.2)‖ ≤ 1 * C' * C := by
          gcongr
          · exact Real.abs_sin_le_one θ
          · exact hC' _
          · exact hC _
      _ = C' * C := by ring
  have e5 : ∫ p, Φ3 p ∂((γ).prod γ) = -s * ∫ x, ⟪Gψ x, Gint g θ x⟫ ∂γ := by
    rw [integral_prod _ hΦ3, ← integral_const_mul]
    congr 1; funext x
    simp only [Φ3, Gint]
    rw [integral_inner (integrable_bdd_compV hg hC θ x), real_inner_smul_left]
  rw [e1, e2, e3, e4, e5]

end MemOracleLB.Optimization.BL


open scoped RealInnerProductSpace

namespace MemOracleLB.Optimization.BL

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

lemma cs_proj {N : ℕ} (L : Fin N → Submodule ℝ V) (c : Fin N → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hproj : ∀ x : V, ∑ s, c s * ‖(L s).orthogonalProjectionOnto x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (β : Fin N → V) (hβ : ∀ s, β s ∈ L s) :
    ‖∑ s, c s • β s‖ ^ 2 ≤ ∑ s, c s * ‖β s‖ ^ 2 := by
  set w := ∑ s, c s • β s
  have h1 : ‖w‖ ^ 2 = ∑ s, c s * ⟪β s, w⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [show w = ∑ s, c s • β s from rfl]
    rw [sum_inner]
    simp only [real_inner_smul_left]
    rfl
  have h2 : ∀ s, ⟪β s, w⟫ ≤ (‖β s‖ ^ 2 + ‖(L s).orthogonalProjectionOnto w‖ ^ 2) / 2 := by
    intro s
    have e : ⟪β s, w⟫ = ⟪(⟨β s, hβ s⟩ : L s), (L s).orthogonalProjectionOnto w⟫ :=
      by rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [e]
    have := real_inner_le_norm (⟨β s, hβ s⟩ : L s) ((L s).orthogonalProjectionOnto w)
    have h3 : ‖(⟨β s, hβ s⟩ : L s)‖ = ‖β s‖ := rfl
    rw [h3] at this
    nlinarith [sq_nonneg (‖β s‖ - ‖(L s).orthogonalProjectionOnto w‖)]
  have h4 : ∑ s, c s * ⟪β s, w⟫ ≤
      ∑ s, c s * ((‖β s‖ ^ 2 + ‖(L s).orthogonalProjectionOnto w‖ ^ 2) / 2) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h2 s) (hc s)
  have h5 : ∑ s, c s * ((‖β s‖ ^ 2 + ‖(L s).orthogonalProjectionOnto w‖ ^ 2) / 2) =
      ((∑ s, c s * ‖β s‖ ^ 2) + ∑ s, c s * ‖(L s).orthogonalProjectionOnto w‖ ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    congr 1; funext s; ring
  have h6 := hproj w
  linarith

/-- pointwise sign of the derivative integrand -/
lemma pointwise_nonpos {N : ℕ} (L : Fin N → Submodule ℝ V) (c : Fin N → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hproj : ∀ x : V, ∑ s, c s * ‖(L s).orthogonalProjectionOnto x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (e co : ℝ) (he : 0 ≤ e) (hco : 0 ≤ co) (u : Fin N → ℝ) (hu : ∀ s, 0 < u s)
    (G : Fin N → V) (hG : ∀ s, G s ∈ L s) :
    ∑ s, c s * ⟪(e / u s) • (∑ r, c r • ((u r)⁻¹ • (co • G r)) - (u s)⁻¹ • (co • G s)), G s⟫
      ≤ 0 := by
  set β : Fin N → V := fun r => (u r)⁻¹ • G r
  have hβ : ∀ s, β s ∈ L s := fun s => (L s).smul_mem _ (hG s)
  set W := ∑ r, c r • β r
  have hW : ∑ r, c r • ((u r)⁻¹ • (co • G r)) = co • W := by
    rw [Finset.smul_sum]; congr 1; funext r
    simp only [β]; rw [smul_comm co, smul_comm (u r)⁻¹ co]
  have hterm : ∀ s, c s * ⟪(e / u s) • (∑ r, c r • ((u r)⁻¹ • (co • G r)) - (u s)⁻¹ • (co • G s)),
      G s⟫ = e * co * (c s * ⟪W, β s⟫ - c s * ‖β s‖ ^ 2) := by
    intro s
    have hGs : G s = u s • β s := by
      simp only [β]; rw [smul_smul, mul_inv_cancel₀ (hu s).ne', one_smul]
    rw [hW, show (u s)⁻¹ • (co • G s) = co • β s by
      simp only [β]; rw [smul_comm]]
    rw [hGs, ← smul_sub, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, real_inner_self_eq_norm_sq]
    have hus : u s ≠ 0 := (hu s).ne'
    field_simp
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum : ∑ s, c s * ⟪W, β s⟫ = ‖W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [show W = ∑ r, c r • β r from rfl]
    rw [inner_sum]; simp only [real_inner_smul_right]; rfl
  rw [hsum]
  have := cs_proj L c hc hproj β hβ
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he hco) (by linarith)

end MemOracleLB.Optimization.BL


open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace MemOracleLB.Optimization.BL

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin d))

/-- hypotheses on the family of test functions -/
structure FamOK {N : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a B C : ℝ) : Prop where
  ha : 0 < a
  hC0 : 0 ≤ C
  hf : ∀ s x, HasFDerivAt (f s) (innerSL ℝ (g s x)) x
  hg : ∀ s, Continuous (g s)
  hfa : ∀ s x, a ≤ f s x
  hfB : ∀ s x, f s x ≤ B
  hgC : ∀ s x, ‖g s x‖ ≤ C

noncomputable def Hf {N : ℕ} (c : Fin N → ℝ) (f : Fin N → V → ℝ) (θ : ℝ) (x : V) : ℝ :=
  ∑ s, c s * Real.log (U (f s) θ x)

noncomputable def Zf {N : ℕ} (c : Fin N → ℝ) (f : Fin N → V → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, Real.exp (Hf c f θ x) ∂γ

noncomputable def Zd {N : ℕ} (c : Fin N → ℝ) (f : Fin N → V → ℝ) (g : Fin N → V → V)
    (θ : ℝ) : ℝ :=
  ∫ x, Real.exp (Hf c f θ x) * ∑ s, c s * (Ut (g s) θ x / U (f s) θ x) ∂γ

section
variable {N : ℕ} {c : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a B C : ℝ}

lemma FamOK.absB (h : FamOK f g a B C) (s : Fin N) (x : V) : |f s x| ≤ B :=
  abs_le.2 ⟨by linarith [h.hfa s x, h.hfB s x, h.ha], h.hfB s x⟩

lemma FamOK.contf (h : FamOK f g a B C) (s : Fin N) : Continuous (f s) :=
  continuous_iff_continuousAt.2 fun x => (h.hf s x).continuousAt

lemma FamOK.U_ge (h : FamOK f g a B C) (s : Fin N) (θ : ℝ) (x : V) : a ≤ U (f s) θ x :=
  le_U (h.contf s) (h.absB s) θ x (h.hfa s)

lemma FamOK.U_le (h : FamOK f g a B C) (s : Fin N) (θ : ℝ) (x : V) : U (f s) θ x ≤ B :=
  BL.U_le (h.contf s) (h.absB s) θ x (h.hfB s)

lemma FamOK.U_pos (h : FamOK f g a B C) (s : Fin N) (θ : ℝ) (x : V) : 0 < U (f s) θ x :=
  h.ha.trans_le (h.U_ge s θ x)

lemma FamOK.hasFDerivAt_U (h : FamOK f g a B C) (s : Fin N) (θ : ℝ) (x : V) :
    HasFDerivAt (U (f s) θ) (innerSL ℝ (Real.cos θ • Gint (g s) θ x)) x :=
  BL.hasFDerivAt_U (h.hf s) (h.hg s) (h.absB s) (h.hgC s) θ x

lemma FamOK.contU (h : FamOK f g a B C) (s : Fin N) (θ : ℝ) : Continuous (U (f s) θ) :=
  continuous_iff_continuousAt.2 fun x => (h.hasFDerivAt_U s θ x).continuousAt

lemma FamOK.contH (h : FamOK f g a B C) (θ : ℝ) : Continuous (Hf c f θ) := by
  unfold Hf
  exact continuous_finset_sum _ fun s _ =>
    continuous_const.mul ((h.contU s θ).log fun x => (h.U_pos s θ x).ne')

lemma FamOK.H_le (h : FamOK f g a B C) (hc : ∀ s, 0 ≤ c s) (θ : ℝ) (x : V) :
    Hf c f θ x ≤ ∑ s, c s * Real.log B := by
  unfold Hf
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log (h.U_pos s θ x) (h.U_le s θ x)) (hc s)

lemma FamOK.measurable_Zd_integrand (h : FamOK f g a B C) (θ : ℝ) :
    AEStronglyMeasurable (fun x => Real.exp (Hf c f θ x) *
      ∑ s, c s * (Ut (g s) θ x / U (f s) θ x)) γ := by
  refine (Measurable.aestronglyMeasurable ?_)
  refine (Real.continuous_exp.comp (h.contH θ)).measurable.mul ?_
  refine Finset.measurable_sum _ fun s _ => measurable_const.mul ?_
  exact (measurable_Ut (h.hg s) θ).measurable.div (h.contU s θ).measurable

lemma FamOK.hasDerivAt_Z (h : FamOK f g a B C) (hc : ∀ s, 0 ≤ c s) (θ₀ : ℝ) :
    HasDerivAt (Zf c f) (Zd c f g θ₀) θ₀ := by
  have hC0 : 0 ≤ C := h.hC0
  set E0 := Real.exp (∑ s, c s * Real.log B)
  have hE0 : ∀ θ x, Real.exp (Hf c f θ x) ≤ E0 := fun θ x =>
    Real.exp_le_exp.2 (h.H_le hc θ x)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (s := Set.univ)
    (x₀ := θ₀) (F := fun θ x => Real.exp (Hf c f θ x))
    (F' := fun θ x => Real.exp (Hf c f θ x) * ∑ s, c s * (Ut (g s) θ x / U (f s) θ x))
    (bound := fun x => E0 * ∑ s, c s * (C * (‖x‖ + mom1 d) / a)) Filter.univ_mem
    (Eventually.of_forall fun θ => (Real.continuous_exp.comp (h.contH θ)).aestronglyMeasurable)
    (Integrable.of_bound (Real.continuous_exp.comp (h.contH θ₀)).aestronglyMeasurable E0
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hE0 _ _))
    (h.measurable_Zd_integrand θ₀)
    (ae_of_all _ fun x θ _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (hE0 θ x) ?_ (abs_nonneg _) (Real.exp_pos _).le |>.trans le_rfl
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [abs_mul, abs_of_nonneg (hc s), abs_div, abs_of_pos (h.U_pos s θ x)]
      refine mul_le_mul_of_nonneg_left ?_ (hc s)
      exact div_le_div₀ (mul_nonneg hC0 (add_nonneg (norm_nonneg _) mom1_nonneg)) (abs_Ut_le (h.hg s) (h.hgC s) θ x) h.ha (h.U_ge s θ x))
    (by
      refine Integrable.const_mul ?_ E0
      refine integrable_finset_sum _ fun s _ => Integrable.const_mul ?_ (c s)
      refine Integrable.div_const ?_ a
      exact (integrable_norm_gauss.add (integrable_const (mom1 d))).const_mul C)
    (ae_of_all _ fun x θ _ => by
      have hs : ∀ s ∈ Finset.univ, HasDerivAt (fun θ => c s * Real.log (U (f s) θ x))
          (c s * (Ut (g s) θ x / U (f s) θ x)) θ := fun s _ =>
        ((hasDerivAt_U_theta (h.hf s) (h.hg s) (h.absB s) (h.hgC s) x θ).log
          (h.U_pos s θ x).ne').const_mul (c s)
      exact (HasDerivAt.fun_sum hs).exp)
  exact key.2

end
end MemOracleLB.Optimization.BL


open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace MemOracleLB.Optimization.BL

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin d))

section
variable {N : ℕ} {c : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a B C : ℝ}

/-- the test function ψ_s = exp(H - log U_s) and its gradient -/
noncomputable def Kf (c : Fin N → ℝ) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (s : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Hf c f θ x - Real.log (U (f s) θ x)

noncomputable def Gψ (c : Fin N → ℝ) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : ℝ) (s : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Real.exp (Kf c f θ s x) • (∑ r, c r • ((U (f r) θ x)⁻¹ • (Real.cos θ • Gint (g r) θ x)) -
    (U (f s) θ x)⁻¹ • (Real.cos θ • Gint (g s) θ x))

lemma innerSL_combo {N : ℕ} (e : ℝ) (α u : Fin N → ℝ) (w : Fin N → V) (u0 : ℝ) (w0 : V) :
    e • (∑ r ∈ Finset.univ, α r • (u r • innerSL ℝ (w r)) - u0 • innerSL ℝ w0) =
      innerSL ℝ (e • (∑ r, α r • (u r • w r) - u0 • w0)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [innerSL_apply_apply, real_inner_smul_left, inner_sub_left, sum_inner,
    real_inner_smul_left, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    smul_eq_mul, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    smul_eq_mul, smul_eq_mul, real_inner_smul_left, real_inner_smul_left]

lemma FamOK.hasFDerivAt_ψ (h : FamOK f g a B C) (θ : ℝ) (s : Fin N) (x : V) :
    HasFDerivAt (fun x => Real.exp (Kf c f θ s x)) (innerSL ℝ (Gψ c f g θ s x)) x := by
  have hlog : ∀ r, HasFDerivAt (fun x => Real.log (U (f r) θ x))
      ((U (f r) θ x)⁻¹ • innerSL ℝ (Real.cos θ • Gint (g r) θ x)) x := fun r =>
    (h.hasFDerivAt_U r θ x).log (h.U_pos r θ x).ne'
  have hH := HasFDerivAt.fun_sum (u := Finset.univ) (fun r _ => (hlog r).const_mul (c r))
  have hK := (hH.fun_sub (hlog s)).exp
  have e := innerSL_combo (Real.exp (∑ r ∈ Finset.univ, c r * Real.log (U (f r) θ x) -
      Real.log (U (f s) θ x))) c (fun r => (U (f r) θ x)⁻¹)
    (fun r => Real.cos θ • Gint (g r) θ x) (U (f s) θ x)⁻¹ (Real.cos θ • Gint (g s) θ x)
  rw [e] at hK
  simp only [Gψ, Kf, Hf]
  exact hK

lemma FamOK.contKf (h : FamOK f g a B C) (θ : ℝ) (s : Fin N) : Continuous (Kf c f θ s) := by
  unfold Kf
  exact (h.contH θ).sub ((h.contU s θ).log fun x => (h.U_pos s θ x).ne')

lemma FamOK.contGψ (h : FamOK f g a B C) (θ : ℝ) (s : Fin N) : Continuous (Gψ c f g θ s) := by
  have hUinv : ∀ r, Continuous fun x => (U (f r) θ x)⁻¹ := fun r =>
    (h.contU r θ).inv₀ fun x => (h.U_pos r θ x).ne'
  have hG : ∀ r, Continuous (Gint (g r) θ) := fun r => continuous_Gint (h.hg r) (h.hgC r) θ
  have hE : Continuous fun x => Real.exp (Kf c f θ s x) :=
    Real.continuous_exp.comp (h.contKf θ s)
  unfold Gψ
  fun_prop

lemma FamOK.Kf_le (h : FamOK f g a B C) (hc : ∀ s, 0 ≤ c s) (θ : ℝ) (s : Fin N) (x : V) :
    Kf c f θ s x ≤ ∑ s, c s * Real.log B - Real.log a := by
  unfold Kf
  have := h.H_le hc θ x
  have := Real.log_le_log h.ha (h.U_ge s θ x)
  linarith

lemma FamOK.norm_Gψ_le (h : FamOK f g a B C) (hc : ∀ s, 0 ≤ c s) (θ : ℝ) (s : Fin N) (x : V) :
    ‖Gψ c f g θ s x‖ ≤ Real.exp (∑ s, c s * Real.log B - Real.log a) *
      (∑ r, c r * (a⁻¹ * C) + a⁻¹ * C) := by
  have hpiece : ∀ r, ‖(U (f r) θ x)⁻¹ • (Real.cos θ • Gint (g r) θ x)‖ ≤ a⁻¹ * C := by
    intro r
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_of_pos (h.U_pos r θ x)]
    have h1 := norm_Gint_le (h.hg r) (h.hgC r) θ x
    have h2 := Real.abs_cos_le_one θ
    have h3 : (U (f r) θ x)⁻¹ ≤ a⁻¹ := inv_anti₀ h.ha (h.U_ge r θ x)
    have ha' : 0 ≤ a⁻¹ := inv_nonneg.2 h.ha.le
    calc (U (f r) θ x)⁻¹ * (|Real.cos θ| * ‖Gint (g r) θ x‖) ≤ a⁻¹ * (1 * C) := by
          gcongr
      _ = a⁻¹ * C := by ring
  unfold Gψ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.2 (h.Kf_le hc θ s x)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hpiece s))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc r)]
  exact mul_le_mul_of_nonneg_left (hpiece r) (hc r)

lemma Gint_mem {L : Submodule ℝ V} {g' : V → V} {C' : ℝ} (hg : Continuous g')
    (hC : ∀ x, ‖g' x‖ ≤ C') (hgL : ∀ x, g' x ∈ L) (θ : ℝ) (x : V) : Gint g' θ x ∈ L := by
  unfold Gint
  exact Convex.integral_mem (L.convex) (L.closed_of_finiteDimensional)
    (ae_of_all _ fun y => hgL _) (integrable_bdd_compV hg hC θ x)

lemma FamOK.Zd_nonneg (h : FamOK f g a B C) (hc : ∀ s, 0 ≤ c s)
    {L : Fin N → Submodule ℝ V}
    (hproj : ∀ x : V, ∑ s, c s * ‖(L s).orthogonalProjectionOnto x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (hgL : ∀ s x, g s x ∈ L s) (θ : ℝ) (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    0 ≤ Zd c f g θ := by
  have hsi : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,
    Real.pi_pos])
  have hco : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  set E1 := Real.exp (∑ s, c s * Real.log B - Real.log a)
  have hψ_eq : ∀ s x, Real.exp (Kf c f θ s x) = Real.exp (Hf c f θ x) / U (f s) θ x := by
    intro s x
    rw [Kf, Real.exp_sub, Real.exp_log (h.U_pos s θ x)]
  have hψ_le : ∀ s x, |Real.exp (Kf c f θ s x)| ≤ E1 := fun s x => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (h.Kf_le hc θ s x)
  have hint1 : ∀ s, Integrable (fun x => Real.exp (Kf c f θ s x) * Ut (g s) θ x) γ := by
    intro s
    refine (((integrable_norm_gauss.add (integrable_const (mom1 d))).const_mul C).const_mul
      E1).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (Real.continuous_exp.comp (h.contKf θ s)).aestronglyMeasurable.mul
        (measurable_Ut (h.hg s) θ).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hψ_le s x) (abs_Ut_le (h.hg s) (h.hgC s) θ x) (abs_nonneg _)
        ((abs_nonneg _).trans (hψ_le s x))
  set GB := E1 * (∑ r, c r * (a⁻¹ * C) + a⁻¹ * C)
  have hint2 : ∀ s, Integrable (fun x => c s * ⟪Gψ c f g θ s x, Gint (g s) θ x⟫) γ := by
    intro s
    refine Integrable.const_mul (Integrable.of_bound ((h.contGψ θ s).inner
      (continuous_Gint (h.hg s) (h.hgC s) θ)).aestronglyMeasurable (GB * C)
      (ae_of_all _ fun x => ?_)) _
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h.norm_Gψ_le hc θ s x)
      (norm_Gint_le (h.hg s) (h.hgC s) θ x) (norm_nonneg _) ((norm_nonneg _).trans
        (h.norm_Gψ_le hc θ s x)))
  have e1 : Zd c f g θ = ∑ s, c s * ∫ x, Real.exp (Kf c f θ s x) * Ut (g s) θ x ∂γ := by
    have hr : ∑ s, c s * ∫ x, Real.exp (Kf c f θ s x) * Ut (g s) θ x ∂γ =
        ∫ x, ∑ s, c s * (Real.exp (Kf c f θ s x) * Ut (g s) θ x) ∂γ := by
      rw [integral_finset_sum _ fun s _ => (hint1 s).const_mul (c s)]
      simp only [integral_const_mul]
    rw [hr]
    unfold Zd
    congr 1; funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hψ_eq]; ring
  have e2 : ∀ s, ∫ x, Real.exp (Kf c f θ s x) * Ut (g s) θ x ∂γ =
      -(Real.sin θ) * ∫ x, ⟪Gψ c f g θ s x, Gint (g s) θ x⟫ ∂γ := fun s =>
    key_identity (h.hg s) (h.hgC s) (h.hasFDerivAt_ψ θ s) (h.contGψ θ s) (hψ_le s)
      (h.norm_Gψ_le hc θ s) θ
  have e3 : Zd c f g θ = -(Real.sin θ) *
      ∫ x, ∑ s, c s * ⟪Gψ c f g θ s x, Gint (g s) θ x⟫ ∂γ := by
    rw [e1, integral_finset_sum _ fun s _ => hint2 s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [e2, integral_const_mul]; ring
  rw [e3]
  refine mul_nonneg_of_nonpos_of_nonpos (by linarith) (integral_nonpos fun x => ?_)
  have := pointwise_nonpos L c hc hproj (Real.exp (Hf c f θ x)) (Real.cos θ)
    (Real.exp_pos _).le hco (fun s => U (f s) θ x) (fun s => h.U_pos s θ x)
    (fun s => Gint (g s) θ x) (fun s => Gint_mem (h.hg s) (h.hgC s) (hgL s) θ x)
  refine le_of_eq_of_le ?_ this
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Gψ, hψ_eq]

/-- **Functional Gaussian Brascamp–Lieb** for smooth bounded positive test functions. -/
theorem FamOK.fbl (h : FamOK f g a B C) (hc : ∀ s, 0 ≤ c s)
    {L : Fin N → Submodule ℝ V}
    (hproj : ∀ x : V, ∑ s, c s * ‖(L s).orthogonalProjectionOnto x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (hgL : ∀ s x, g s x ∈ L s) :
    ∫ x, Real.exp (∑ s, c s * Real.log (f s x)) ∂γ ≤
      Real.exp (∑ s, c s * Real.log (∫ y, f s y ∂γ)) := by
  have hD : ∀ θ, HasDerivAt (Zf c f) (Zd c f g θ) θ := h.hasDerivAt_Z hc
  have hmono : MonotoneOn (Zf c f) (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun θ _ => (hD θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hD θ).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [(hD θ).deriv]
    rw [interior_Icc] at hθ
    exact h.Zd_nonneg hc hproj hgL θ (Set.Ioo_subset_Icc_self hθ)
  have := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  simp only [Zf, Hf, U_zero, U_pi_div_two] at this
  simpa using this

end
end MemOracleLB.Optimization.BL


open MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace MemOracleLB.Optimization.BL

section Apx
set_option linter.unusedSectionVars false
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Donsker–Varadhan value of a test function. -/
noncomputable def dvVal (ν ρ : Measure F) (φ : F → ℝ) : ℝ :=
  ∫ x, φ x ∂ν - Real.log (∫ x, Real.exp (φ x) ∂ρ)

/-- comparison of DV values for nearby bounded test functions -/
lemma dvVal_compare (ν ρ : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {φ ψ : F → ℝ} (hφm : Measurable φ) (hψm : Measurable ψ) {M η : ℝ}
    (hφ : ∀ x, |φ x| ≤ M) (hψ : ∀ x, |ψ x| ≤ M + 1)
    (hν : ∫ x, |ψ x - φ x| ∂ν ≤ η) (hρ : ∫ x, |ψ x - φ x| ∂ρ ≤ η) :
    dvVal ν ρ φ - η - Real.exp (2 * M + 1) * η ≤ dvVal ν ρ ψ := by
  have iφ : ∀ μ : Measure F, IsProbabilityMeasure μ → Integrable φ μ := fun μ _ =>
    Integrable.of_bound hφm.aestronglyMeasurable M (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hφ x)
  have iψ : ∀ μ : Measure F, IsProbabilityMeasure μ → Integrable ψ μ := fun μ _ =>
    Integrable.of_bound hψm.aestronglyMeasurable (M + 1) (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hψ x)
  have ieφ : Integrable (fun x => Real.exp (φ x)) ρ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hφm).aestronglyMeasurable
      (Real.exp M) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (hφ x)))
  have ieψ : Integrable (fun x => Real.exp (ψ x)) ρ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hψm).aestronglyMeasurable
      (Real.exp (M + 1)) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (hψ x)))
  have idiff : ∀ μ : Measure F, IsProbabilityMeasure μ → Integrable (fun x => |ψ x - φ x|) μ :=
    fun μ h => ((iψ μ h).sub (iφ μ h)).abs
  -- integral of ψ
  have h1 : ∫ x, φ x ∂ν - η ≤ ∫ x, ψ x ∂ν := by
    have : ∫ x, φ x ∂ν - ∫ x, ψ x ∂ν ≤ ∫ x, |ψ x - φ x| ∂ν := by
      rw [← integral_sub (iφ ν inferInstance) (iψ ν inferInstance)]
      exact integral_mono ((iφ ν inferInstance).sub (iψ ν inferInstance)) (idiff ν inferInstance)
        fun x => by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  -- exponential moment
  have hexp : ∀ x, Real.exp (ψ x) ≤ Real.exp (φ x) + Real.exp (M + 1) * |ψ x - φ x| := by
    intro x
    have := Real.add_one_le_exp (φ x - ψ x)
    have e : Real.exp (φ x) = Real.exp (ψ x) * Real.exp (φ x - ψ x) := by
      rw [← Real.exp_add]; ring_nf
    have hb : Real.exp (ψ x) ≤ Real.exp (M + 1) := Real.exp_le_exp.2 (le_of_abs_le (hψ x))
    have h4 : Real.exp (ψ x) * (ψ x - φ x) ≤ Real.exp (M + 1) * |ψ x - φ x| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    have h5 : Real.exp (ψ x) * (φ x - ψ x + 1) ≤ Real.exp (φ x) := by
      rw [e]; exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    nlinarith [Real.exp_pos (ψ x)]
  have h2 : ∫ x, Real.exp (ψ x) ∂ρ ≤ ∫ x, Real.exp (φ x) ∂ρ + Real.exp (M + 1) * η := by
    calc ∫ x, Real.exp (ψ x) ∂ρ ≤ ∫ x, (Real.exp (φ x) + Real.exp (M + 1) * |ψ x - φ x|) ∂ρ :=
          integral_mono ieψ (ieφ.add ((idiff ρ inferInstance).const_mul _)) hexp
      _ = ∫ x, Real.exp (φ x) ∂ρ + Real.exp (M + 1) * ∫ x, |ψ x - φ x| ∂ρ := by
          rw [integral_add ieφ ((idiff ρ inferInstance).const_mul _), integral_const_mul]
      _ ≤ _ := by gcongr
  have hlow : Real.exp (-M) ≤ ∫ x, Real.exp (φ x) ∂ρ := by
    calc Real.exp (-M) = ∫ _, Real.exp (-M) ∂ρ := by simp
      _ ≤ _ := integral_mono (integrable_const _) ieφ fun x =>
          Real.exp_le_exp.2 (by linarith [neg_abs_le (φ x), hφ x])
  have hpos := (Real.exp_pos (-M)).trans_le hlow
  have hψpos : 0 < ∫ x, Real.exp (ψ x) ∂ρ := integral_exp_pos ieψ
  have h3 : Real.log (∫ x, Real.exp (ψ x) ∂ρ) ≤
      Real.log (∫ x, Real.exp (φ x) ∂ρ) + Real.exp (2 * M + 1) * η := by
    have hη : 0 ≤ η := le_trans (integral_nonneg fun x => abs_nonneg _) hρ
    set A := ∫ x, Real.exp (φ x) ∂ρ
    have := Real.log_le_sub_one_of_pos (x := (∫ x, Real.exp (ψ x) ∂ρ) / A) (div_pos hψpos hpos)
    rw [Real.log_div hψpos.ne' hpos.ne'] at this
    have hq : (∫ x, Real.exp (ψ x) ∂ρ) / A - 1 ≤ Real.exp (M + 1) * η / A := by
      rw [div_sub_one hpos.ne', div_le_div_iff_of_pos_right hpos]; linarith
    have hq2 : Real.exp (M + 1) * η / A ≤ Real.exp (2 * M + 1) * η := by
      rw [div_le_iff₀ hpos]
      calc Real.exp (M + 1) * η = Real.exp (2 * M + 1) * η * Real.exp (-M) := by
            rw [mul_right_comm, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (2 * M + 1) * η * A := by gcongr
    linarith
  unfold dvVal
  linarith

/-- truncated log-likelihood ratio -/
noncomputable def trunc (ν ρ : Measure F) (M : ℝ) (x : F) : ℝ :=
  if (ν.rnDeriv ρ x).toReal = 0 then -M else max (-M) (min M (llr ν ρ x))

lemma abs_trunc_le (ν ρ : Measure F) {M : ℝ} (hM : 0 ≤ M) (x : F) : |trunc ν ρ M x| ≤ M := by
  unfold trunc
  split_ifs
  · rw [abs_neg, abs_of_nonneg hM]
  · rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)

lemma measurable_trunc (ν ρ : Measure F) (M : ℝ) : Measurable (trunc ν ρ M) := by
  unfold trunc
  refine Measurable.ite ?_ measurable_const
    (measurable_const.max (measurable_const.min (measurable_llr ν ρ)))
  exact (Measure.measurable_rnDeriv ν ρ).ennreal_toReal (measurableSet_singleton 0)

lemma exp_trunc_le (ν ρ : Measure F) (M : ℝ) (x : F) :
    Real.exp (trunc ν ρ M x) ≤ (ν.rnDeriv ρ x).toReal + Real.exp (-M) := by
  unfold trunc
  split_ifs with h
  · rw [h]; simp
  · have hr : 0 < (ν.rnDeriv ρ x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
    have hl : Real.exp (min M (llr ν ρ x)) ≤ (ν.rnDeriv ρ x).toReal := by
      calc Real.exp (min M (llr ν ρ x)) ≤ Real.exp (llr ν ρ x) :=
            Real.exp_le_exp.2 (min_le_right _ _)
        _ = _ := by rw [llr, Real.exp_log hr]
    rcases max_choice (-M) (min M (llr ν ρ x)) with e | e <;> rw [e]
    · linarith
    · linarith [Real.exp_pos (-M)]

lemma integral_exp_trunc_le (ν ρ : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hac : ν ≪ ρ) {M : ℝ} (hM : 0 ≤ M) :
    ∫ x, Real.exp (trunc ν ρ M x) ∂ρ ≤ 1 + Real.exp (-M) := by
  have ie : Integrable (fun x => Real.exp (trunc ν ρ M x)) ρ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp
      (measurable_trunc ν ρ M)).aestronglyMeasurable (Real.exp M) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (abs_trunc_le ν ρ hM x)))
  have ir : Integrable (fun x => (ν.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  calc ∫ x, Real.exp (trunc ν ρ M x) ∂ρ ≤ ∫ x, ((ν.rnDeriv ρ x).toReal + Real.exp (-M)) ∂ρ :=
        integral_mono ie (ir.add (integrable_const _)) (exp_trunc_le ν ρ M)
    _ = 1 + Real.exp (-M) := by
        rw [integral_add ir (integrable_const _), Measure.integral_toReal_rnDeriv hac]
        simp

lemma tendsto_integral_trunc (ν ρ : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hac : ν ≪ ρ) (hint : Integrable (llr ν ρ) ν) :
    Tendsto (fun n : ℕ => ∫ x, trunc ν ρ n x ∂ν) atTop (𝓝 (∫ x, llr ν ρ x ∂ν)) := by
  have hpos : ∀ᵐ x ∂ν, (ν.rnDeriv ρ x).toReal ≠ 0 := by
    filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top ν ρ)] with x h1 h2
    exact (ENNReal.toReal_pos h1.ne' h2.ne).ne'
  refine tendsto_integral_of_dominated_convergence (fun x => |llr ν ρ x|)
    (fun n => (measurable_trunc ν ρ n).aestronglyMeasurable) hint.abs
    (fun n => ?_) ?_
  · filter_upwards [hpos] with x hx
    rw [Real.norm_eq_abs, trunc, if_neg hx]
    rw [abs_le]; constructor
    · have : -|llr ν ρ x| ≤ max (-(n : ℝ)) (min (n : ℝ) (llr ν ρ x)) := by
        rcases le_total (n : ℝ) (llr ν ρ x) with h | h
        · rw [min_eq_left h]; exact le_max_of_le_right (by linarith [abs_nonneg (llr ν ρ x),
            (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        · rw [min_eq_right h]; exact le_max_of_le_right (neg_abs_le _)
      exact this
    · refine max_le ?_ ?_
      · linarith [abs_nonneg (llr ν ρ x), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · exact (min_le_right _ _).trans (le_abs_self _)
  · filter_upwards [hpos] with x hx
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |llr ν ρ x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : |llr ν ρ x| ≤ n := hN.trans (Nat.cast_le.2 hn)
    rw [trunc, if_neg hx, min_eq_right (le_of_abs_le hn'),
      max_eq_right (by linarith [neg_abs_le (llr ν ρ x)])]

/-- Step A: a bounded measurable test function with almost optimal DV value. -/
lemma exists_trunc (ν ρ : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hfin : klDiv ν ρ ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ (klDiv ν ρ).toReal - ε ≤ dvVal ν ρ (trunc ν ρ M) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hfin
  have hD : (klDiv ν ρ).toReal = ∫ x, llr ν ρ x ∂ν :=
    toReal_klDiv_of_measure_eq hac (by simp)
  have t1 := tendsto_integral_trunc ν ρ hac hint
  have t2 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have e1 := (t1.eventually (Ioi_mem_nhds (show ∫ x, llr ν ρ x ∂ν - ε / 2 < ∫ x, llr ν ρ x ∂ν
    by linarith)))
  have e2 := t2.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  refine ⟨n, Nat.cast_nonneg n, ?_⟩
  have hint2 : 0 < ∫ x, Real.exp (trunc ν ρ n x) ∂ρ := integral_exp_pos
    (Integrable.of_bound (Real.continuous_exp.measurable.comp
      (measurable_trunc ν ρ n)).aestronglyMeasurable (Real.exp n) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (abs_trunc_le ν ρ (Nat.cast_nonneg n) x))))
  have hlog : Real.log (∫ x, Real.exp (trunc ν ρ n x) ∂ρ) ≤ Real.exp (-(n : ℝ)) := by
    have := Real.log_le_sub_one_of_pos hint2
    have := integral_exp_trunc_le ν ρ hac (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  unfold dvVal
  linarith

end Apx
end MemOracleLB.Optimization.BL


open MeasureTheory ProbabilityTheory Filter Topology InformationTheory Metric
open scoped RealInnerProductSpace ContDiff

namespace MemOracleLB.Optimization.BL

section Apx2
set_option linter.unusedSectionVars false
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma abs_clamp_sub_le {M a b : ℝ} (hb : |b| ≤ M) :
    |max (-M) (min M a) - b| ≤ |a - b| := by
  have hb' : b = max (-M) (min M b) := by
    rw [min_eq_right (le_of_abs_le hb), max_eq_right (by linarith [neg_abs_le b])]
  conv_lhs => rw [hb']
  calc |max (-M) (min M a) - max (-M) (min M b)|
      = |max (min M a) (-M) - max (min M b) (-M)| := by rw [max_comm (-M), max_comm (-M)]
    _ ≤ |min M a - min M b| := abs_max_sub_max_le_abs _ _ _
    _ ≤ |a - b| := by
        have := abs_min_sub_min_le_max M a M b
        rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this

/-- Steps B and C: a smooth compactly supported function close to a bounded measurable one. -/
lemma exists_smooth_close (ν ρ : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {T : F → ℝ} (hTm : Measurable T) {M : ℝ} (hM : 0 ≤ M) (hT : ∀ x, |T x| ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : F → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, |ψ x| ≤ M + 1) ∧
      ∫ x, |ψ x - T x| ∂ν ≤ δ ∧ ∫ x, |ψ x - T x| ∂ρ ≤ δ := by
  set μ := ν + ρ
  have hTμ : Integrable T μ := Integrable.of_bound hTm.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hT x)
  obtain ⟨h, hcs, hint, hc, -⟩ := hTμ.exists_hasCompactSupport_integral_sub_le (half_pos hδ)
  set h' : F → ℝ := fun x => max (-M) (min M (h x))
  have hc' : Continuous h' := by fun_prop
  have hcs' : HasCompactSupport h' :=
    hcs.comp_left (g := fun t : ℝ => max (-M) (min M t)) (by simp [min_eq_right hM]; linarith)
  have hclose : ∀ x, |h' x - T x| ≤ |h x - T x| := fun x => abs_clamp_sub_le (hT x)
  set η := min (δ / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨g0, hg0, hg0c⟩ := (hcs'.uniformContinuous_of_continuous hc').exists_contDiff_dist_le hη
  obtain ⟨R, hR⟩ := (hcs'.isCompact.isBounded).subset_closedBall (0 : F)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  let χ : ContDiffBump (0 : F) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  set ψ : F → ℝ := fun x => χ x * g0 x
  have hψη : ∀ x, |ψ x - h' x| ≤ η := by
    intro x
    have hd : |g0 x - h' x| < η := by simpa [Real.dist_eq] using hg0c x
    by_cases hx : x ∈ closedBall (0 : F) (max R 0 + 1)
    · simp only [ψ, χ.one_of_mem_closedBall hx, one_mul]; exact hd.le
    · have hx' : x ∉ tsupport h' := fun hm => hx (closedBall_subset_closedBall
        (by linarith [le_max_left R 0]) (hR hm))
      have h0 : h' x = 0 := image_eq_zero_of_notMem_tsupport hx'
      rw [h0, sub_zero] at hd ⊢
      simp only [ψ, abs_mul, abs_of_nonneg (χ.nonneg' x)]
      calc χ x * |g0 x| ≤ 1 * |g0 x| := mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)
        _ ≤ η := by rw [one_mul]; exact hd.le
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hψc : Continuous ψ := (χ.contDiff (n := 0)).continuous.mul hg0.continuous
  have ih : ∀ m : Measure F, IsFiniteMeasure m → Integrable (fun x => |h x - T x|) m := by
    intro m _
    refine Integrable.of_bound (hc.measurable.sub hTm).abs.aestronglyMeasurable
      (M + (Classical.choose (hc.bounded_above_of_compact_support hcs))) (ae_of_all _ fun x => ?_)
    have := Classical.choose_spec (hc.bounded_above_of_compact_support hcs) x
    rw [Real.norm_eq_abs, abs_abs]
    calc |h x - T x| ≤ |h x| + |T x| := abs_sub _ _
      _ ≤ _ := by rw [Real.norm_eq_abs] at this; linarith [hT x]
  have key : ∀ m : Measure F, IsProbabilityMeasure m → m ≤ μ →
      ∫ x, |ψ x - T x| ∂m ≤ δ := by
    intro m _ hm
    have i1 : Integrable (fun x => η + |h x - T x|) m := (integrable_const _).add (ih m inferInstance)
    calc ∫ x, |ψ x - T x| ∂m ≤ ∫ x, (η + |h x - T x|) ∂m := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) i1
            (ae_of_all _ fun x => ?_)
          calc |ψ x - T x| ≤ |ψ x - h' x| + |h' x - T x| := abs_sub_le _ _ _
            _ ≤ η + |h x - T x| := add_le_add (hψη x) (hclose x)
      _ = η + ∫ x, |h x - T x| ∂m := by
          rw [integral_add (integrable_const _) (ih m inferInstance)]; simp
      _ ≤ η + ∫ x, |h x - T x| ∂μ := by
          have := integral_mono_measure hm (ae_of_all _ fun x => abs_nonneg (h x - T x))
            (ih μ inferInstance)
          linarith
      _ ≤ δ / 2 + δ / 2 := by
          gcongr
          simpa [Real.norm_eq_abs, abs_sub_comm] using hint
      _ = δ := by ring
  refine ⟨ψ, χ.contDiff.mul hg0, χ.hasCompactSupport.mul_right, fun x => ?_,
    key ν inferInstance (Measure.le_add_right le_rfl),
    key ρ inferInstance (Measure.le_add_left le_rfl)⟩
  have := hψη x
  have : |h' x| ≤ M := by
    simp only [h', abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  calc |ψ x| ≤ |ψ x - h' x| + |h' x| := by
        have := abs_add_le (ψ x - h' x) (h' x); simpa using this
    _ ≤ η + M := add_le_add (hψη x) this
    _ ≤ M + 1 := by linarith

/-- **Approximate Donsker–Varadhan**: smooth test functions with bounded gradient nearly attain
the relative entropy. -/
theorem exists_smooth_test (ν ρ : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hfin : klDiv ν ρ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : F → ℝ) (G : F → F) (M Cg : ℝ), (∀ x, HasFDerivAt φ (innerSL ℝ (G x)) x) ∧
      Continuous G ∧ (∀ x, |φ x| ≤ M) ∧ (∀ x, ‖G x‖ ≤ Cg) ∧
      (klDiv ν ρ).toReal - ε ≤ dvVal ν ρ φ := by
  obtain ⟨M, hM, hT⟩ := exists_trunc ν ρ hfin (half_pos hε)
  set δ := ε / 2 / (1 + Real.exp (2 * M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨ψ, hψ, hψc, hψb, hν, hρ⟩ := exists_smooth_close ν ρ (measurable_trunc ν ρ M) hM
    (abs_trunc_le ν ρ hM) hδ
  have hcmp := dvVal_compare ν ρ (measurable_trunc ν ρ M) hψ.continuous.measurable
    (abs_trunc_le ν ρ hM) hψb hν hρ
  have hδe : δ + Real.exp (2 * M + 1) * δ = ε / 2 := by
    simp only [δ]; field_simp
  have hdiff : ∀ x, HasFDerivAt ψ (fderiv ℝ ψ x) x := fun x =>
    (hψ.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hfc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨Cg, hCg⟩ := hfc.bounded_above_of_compact_support (hψc.fderiv (𝕜 := ℝ))
  refine ⟨ψ, fun x => (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ ψ x), M + 1, Cg,
    fun x => ?_, (InnerProductSpace.toDual ℝ F).symm.continuous.comp hfc, hψb, fun x => ?_, ?_⟩
  · refine (hdiff x).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  · rw [LinearIsometryEquiv.norm_map]; exact hCg x
  · linarith

end Apx2
end MemOracleLB.Optimization.BL


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.BL

lemma gauss_proj {d : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map L.orthogonalProjectionOnto = stdGaussian L := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map L.orthogonalProjectionOnto.continuous.measurable.aemeasurable
    (by fun_prop), charFun_stdGaussian]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [← charFun_apply, charFun_stdGaussian]
  rfl

lemma dv_fbl_combine {d N : ℕ} (L : Fin N → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (c : Fin N → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hproj : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ s, c s * ‖(L s).orthogonalProjectionOnto x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hac : μ ≪ stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hllr : Integrable (llr μ (stdGaussian (EuclideanSpace ℝ (Fin d)))) μ)
    (φ : (s : Fin N) → L s → ℝ) (G : (s : Fin N) → L s → L s) (M Cg : Fin N → ℝ)
    (hφd : ∀ s y, HasFDerivAt (φ s) (innerSL ℝ (G s y)) y) (hGc : ∀ s, Continuous (G s))
    (hφM : ∀ s y, |φ s y| ≤ M s) (hGC : ∀ s y, ‖G s y‖ ≤ Cg s) :
    ∑ s, c s * dvVal (μ.map (L s).orthogonalProjectionOnto) (stdGaussian (L s)) (φ s) ≤
      (klDiv μ (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal := by
  set P := fun s => (L s).orthogonalProjectionOnto
  have hPm : ∀ s, Measurable (P s) := fun s => (P s).continuous.measurable
  have hP : ∀ s, (stdGaussian (EuclideanSpace ℝ (Fin d))).map (P s) = stdGaussian (L s) := fun s => gauss_proj (L s)
  set Mx := ∑ s, |M s|
  set Cx := ∑ s, |Cg s|
  have hMx : ∀ s, M s ≤ Mx := fun s => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun s => |M s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s))
  have hCx : ∀ s, Cg s ≤ Cx := fun s => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun s => |Cg s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s))
  have hCx0 : 0 ≤ Cx := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hφc : ∀ s, Continuous (φ s) := fun s =>
    continuous_iff_continuousAt.2 fun y => (hφd s y).continuousAt
  set f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun s x => Real.exp (φ s (P s x))
  set g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun s x => f s x • ((G s (P s x) : L s) : EuclideanSpace ℝ (Fin d))
  have hfam : FamOK f g (Real.exp (-Mx)) (Real.exp Mx) (Real.exp Mx * Cx) := by
    refine ⟨Real.exp_pos _, by positivity, fun s x => ?_, fun s => ?_, fun s x => ?_,
      fun s x => ?_, fun s x => ?_⟩
    · have h1 := ((hφd s (P s x)).comp x (P s).hasFDerivAt).exp
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, smul_eq_mul, g, f, real_inner_smul_left]
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      rfl
    · exact (Real.continuous_exp.comp ((hφc s).comp (P s).continuous)).smul
        (continuous_subtype_val.comp ((hGc s).comp (P s).continuous))
    · exact Real.exp_le_exp.2 (by linarith [neg_abs_le (φ s (P s x)), hφM s (P s x), hMx s])
    · exact Real.exp_le_exp.2 (by linarith [le_abs_self (φ s (P s x)), hφM s (P s x), hMx s])
    · simp only [g, f]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (φ s (P s x)) ≤ Real.exp Mx := Real.exp_le_exp.2
        (by linarith [le_abs_self (φ s (P s x)), hφM s (P s x), hMx s])
      exact mul_le_mul he ((hGC s _).trans (hCx s)) (norm_nonneg _) (Real.exp_pos _).le
  have hgL : ∀ s x, g s x ∈ L s := fun s x => (L s).smul_mem _ (Submodule.coe_mem _)
  have hfbl := hfam.fbl hc hproj hgL
  have hlogf : ∀ s x, Real.log (f s x) = φ s (P s x) := fun s x => Real.log_exp _
  simp only [hlogf] at hfbl
  have hintf : ∀ s, ∫ x, f s x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = ∫ y, Real.exp (φ s y) ∂(stdGaussian (L s)) := by
    intro s
    rw [← hP s]
    exact (integral_map (hPm s).aemeasurable
      (Real.continuous_exp.comp (hφc s)).aestronglyMeasurable).symm
  simp only [hintf] at hfbl
  -- Donsker–Varadhan
  set H : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∑ s, c s * φ s (P s x)
  have hHc : Continuous H := continuous_finset_sum _ fun s _ =>
    continuous_const.mul ((hφc s).comp (P s).continuous)
  have hHb : ∀ x, |H x| ≤ ∑ s, c s * Mx := fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => by
      rw [abs_mul, abs_of_nonneg (hc s)]
      exact mul_le_mul_of_nonneg_left ((hφM s _).trans (hMx s)) (hc s))
  have hHint : ∀ m : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure m →
      Integrable H m := fun m _ => Integrable.of_bound hHc.aestronglyMeasurable _
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hHb x)
  have hexpint : Integrable (fun x => Real.exp (H x)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    Integrable.of_bound (Real.continuous_exp.comp hHc).aestronglyMeasurable
      (Real.exp (∑ s, c s * Mx)) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (hHb x)))
  have hdv := DonskerVaradhan.integral_sub_klDiv_le_log_integral_exp hac hexpint
    (hHint μ inferInstance) hllr
  have hlog : Real.log (∫ x, Real.exp (H x) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
      ∑ s, c s * Real.log (∫ y, Real.exp (φ s y) ∂(stdGaussian (L s))) := by
    have := Real.log_le_log (integral_exp_pos hexpint) hfbl
    rwa [Real.log_exp] at this
  have hHμ : ∫ x, H x ∂μ = ∑ s, c s * ∫ y, φ s y ∂(μ.map (P s)) := by
    simp only [H]
    have hint' : ∀ s, Integrable (fun x => φ s (P s x)) μ := fun s =>
      Integrable.of_bound ((hφc s).comp (P s).continuous).aestronglyMeasurable (M s)
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hφM s (P s x))
    rw [integral_finset_sum _ fun s _ => (hint' s).const_mul (c s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, integral_map (hPm s).aemeasurable (hφc s).aestronglyMeasurable]
  unfold dvVal
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← hHμ]
  linarith
end MemOracleLB.Optimization.BL

open MemOracleLB.Optimization MemOracleLB.Optimization.BL in
theorem solution {d N : ℕ} (L : Fin N → Submodule ℝ (E d))
    (hL : ∀ s, L s ≠ ⊥) (c : Fin N → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hproj : ∀ x : E d, ∑ s, c s * ‖(L s).orthogonalProjectionOnto x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hK : gaussianEntropy μ ≠ ⊤) :
    ∑ s, ENNReal.ofReal (c s) *
      klDiv (μ.map (L s).orthogonalProjectionOnto) (stdGaussian (L s)) ≤ gaussianEntropy μ := by
  unfold gaussianEntropy at *
  set γ := stdGaussian (E d)
  have hPm : ∀ s, Measurable (L s).orthogonalProjectionOnto := fun s =>
    (L s).orthogonalProjectionOnto.continuous.measurable
  have hP : ∀ s, γ.map (L s).orthogonalProjectionOnto = stdGaussian (L s) := fun s =>
    gauss_proj (L s)
  have hfin : ∀ s, klDiv (μ.map (L s).orthogonalProjectionOnto) (stdGaussian (L s)) ≠ ⊤ := by
    intro s
    rw [← hP s]
    exact ne_top_of_le_ne_top hK (klDiv_map_le μ γ (hPm s))
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 hK
  have hprob : ∀ s, IsProbabilityMeasure (μ.map (L s).orthogonalProjectionOnto) := fun s =>
    Measure.isProbabilityMeasure_map (hPm s).aemeasurable
  have hreal : ∑ s, c s * (klDiv (μ.map (L s).orthogonalProjectionOnto)
      (stdGaussian (L s))).toReal ≤ (klDiv μ γ).toReal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set S := ∑ s, c s
    have hS : 0 ≤ S := Finset.sum_nonneg fun s _ => hc s
    set ε' := ε / (1 + S)
    have hε' : 0 < ε' := by positivity
    choose φ G M Cg hφd hGc hφM hGC hv using fun s =>
      exists_smooth_test (μ.map (L s).orthogonalProjectionOnto) (stdGaussian (L s)) (hfin s) hε'
    have hcomb := dv_fbl_combine L c hc hproj μ hac hllr φ G M Cg hφd hGc hφM hGC
    have h2 : ∑ s, c s * (klDiv (μ.map (L s).orthogonalProjectionOnto)
        (stdGaussian (L s))).toReal ≤ ∑ s, c s * (dvVal (μ.map (L s).orthogonalProjectionOnto)
        (stdGaussian (L s)) (φ s) + ε') :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith [hv s]) (hc s)
    have h3 : ∑ s, c s * (dvVal (μ.map (L s).orthogonalProjectionOnto)
        (stdGaussian (L s)) (φ s) + ε') = ∑ s, c s * dvVal (μ.map (L s).orthogonalProjectionOnto)
        (stdGaussian (L s)) (φ s) + ε' * S := by
      simp only [mul_add, Finset.sum_add_distrib, S, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have h4 : ε' * S ≤ ε := by
      simp only [ε']
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hterm : ∀ s, ENNReal.ofReal (c s) *
      klDiv (μ.map (L s).orthogonalProjectionOnto) (stdGaussian (L s)) =
      ENNReal.ofReal (c s * (klDiv (μ.map (L s).orthogonalProjectionOnto)
        (stdGaussian (L s))).toReal) := by
    intro s
    rw [ENNReal.ofReal_mul (hc s), ENNReal.ofReal_toReal (hfin s)]
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← ENNReal.ofReal_sum_of_nonneg
    (fun s _ => mul_nonneg (hc s) ENNReal.toReal_nonneg), ← ENNReal.ofReal_toReal hK]
  exact ENNReal.ofReal_le_ofReal hreal
