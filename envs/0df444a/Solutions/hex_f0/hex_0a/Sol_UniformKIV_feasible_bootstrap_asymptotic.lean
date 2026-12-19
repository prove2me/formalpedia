-- Prove2me | solution 1 for UniformKIV.feasible_bootstrap_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:34:20.880495+00:00
-- url     : https://prove2.me/submissions/fd8117a8-3796-4207-827d-3d7503b05a1b

import Theorems.hex_35.hex_61.Thm_UniformKIV_proposition_1_v2
import Theorems.hex_72.hex_59.Thm_UniformKIV_U_bounded
import Theorems.hex_f2.hex_57.Thm_UniformKIV_posTrace_cov_le
import Theorems.hex_07.hex_4f.Thm_UniformKIV_theorem_E_1
import Theorems.hex_2f.hex_af.Thm_UniformKIV_lemma_G_1
import Theorems.hex_d8.hex_85.Thm_UniformKIV_hHat_measurable
import Theorems.hex_2c.hex_c4.Thm_UniformKIV_theorem_F_1
import Theorems.hex_42.hex_f0.Thm_UniformKIV_bounded_bernstein_tail
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory Filter

namespace UniformKIV.D1

open UniformKIV

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma isUnit_add_smul (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {c : ℝ} (hc : 0 < c) :
    IsUnit (A + c • (1 : E →L[ℝ] E)) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := c.toNNReal)
    (Real.toNNReal_pos.2 hc) ?_
  intro x
  have h1 : ⟪(A + c • (1 : E →L[ℝ] E)) x, x⟫_ℝ = ⟪A x, x⟫_ℝ + c * ‖x‖ ^ 2 := by
    simp [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  rw [h1, Real.norm_eq_abs, abs_of_nonneg (by have := hpos x; positivity)]
  rw [Real.coe_toNNReal _ hc.le]
  nlinarith [hpos x]

lemma inverse_apply_cancel {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  have : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hu
  simpa using congrArg (fun F : E →L[ℝ] E => F x) this

lemma inverse_apply_of_eq {A : E →L[ℝ] E} (hu : IsUnit A) {x y : E} (h : A y = x) :
    Ring.inverse A x = y := by
  have : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hu
  have := congrArg (fun F : E →L[ℝ] E => F y) this
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
  rw [← h]; exact this

/-- Cauchy–Schwarz for a positive symmetric operator. -/
lemma cs_pos (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (x y : E) :
    ⟪A x, y⟫_ℝ ^ 2 ≤ ⟪A x, x⟫_ℝ * ⟪A y, y⟫_ℝ := by
  have key : ∀ t : ℝ, 0 ≤ ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := by
    intro t
    have := hpos (x + t • y)
    have e : ⟪A (x + t • y), x + t • y⟫_ℝ
        = ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [hsym y x, real_inner_comm (A x) y]
      ring
    linarith
  set a := ⟪A x, x⟫_ℝ
  set b := ⟪A x, y⟫_ℝ
  set c := ⟪A y, y⟫_ℝ
  have ha : 0 ≤ a := hpos x
  have hc : 0 ≤ c := hpos y
  by_cases hc0 : c = 0
  · have hb : b = 0 := by
      by_contra hb
      have h1 := key (-(a + 1) / (2 * b))
      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      rw [hc0, h2] at h1
      linarith
    rw [hb, hc0]; simp
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := key (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp; ring
    rw [h2] at h1
    have h3 : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hcp] at h3
    linarith

end General

section Outer

variable {Ω : Type*} [MeasurableSpace Ω] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma outer_apply (x : F) (y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x : F) (y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : F × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma integrable_outer (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → F} {g : Ω → E}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {a b : ℝ}
    (hfa : ∀ᵐ o ∂P, ‖f o‖ ≤ a) (hgb : ∀ᵐ o ∂P, ‖g o‖ ≤ b) :
    Integrable (fun o => outer (f o) (g o)) P := by
  have hm : AEStronglyMeasurable (fun o => outer (f o) (g o)) P :=
    continuous_outer.comp_aestronglyMeasurable (hf.prodMk hg)
  refine Integrable.of_bound (C := a * b) hm ?_
  filter_upwards [hfa, hgb] with o h1 h2
  refine (norm_outer_le _ _).trans ?_
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

lemma inner_integral_outer (P : Measure Ω) {f : Ω → F} {g : Ω → E}
    (hint : Integrable (fun o => outer (f o) (g o)) P) (y : F) (x : E) :
    ⟪y, (∫ o, outer (f o) (g o) ∂P) x⟫_ℝ = ∫ o, ⟪y, f o⟫_ℝ * ⟪g o, x⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun o => outer (f o) (g o) x) P :=
    (ContinuousLinearMap.apply ℝ F x).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; ext o
  rw [outer_apply, inner_smul_right, mul_comm]

end Outer

section Model

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]

omit [CompleteSpace Hx] [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [CompleteSpace Hz] [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma zSigma_le : zSigma (𝒵 := 𝒵) (𝒳 := 𝒳) ≤ (inferInstance : MeasurableSpace (𝒵 × 𝒳 × ℝ)) :=
  measurable_fst.comap_le

lemma integral_mul_condExp {P : Measure (𝒵 × 𝒳 × ℝ)} [IsFiniteMeasure P]
    {φ f : 𝒵 × 𝒳 × ℝ → ℝ} (hφ : StronglyMeasurable[zSigma] φ)
    (hφf : Integrable (φ * f) P) (hf : Integrable f P) :
    ∫ o, φ o * f o ∂P = ∫ o, φ o * (P[f | zSigma]) o ∂P := by
  have h1 := integral_condExp (μ := P) (f := φ * f) (zSigma_le (𝒳 := 𝒳) (𝒵 := 𝒵))
  rw [← show (∫ o, (φ * f) o ∂P) = ∫ o, φ o * f o ∂P from rfl, ← h1]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hφ hφf hf] with o ho
  simpa using ho

variable (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

lemma psi_aesm (hM : Standing M κx κz σbar) :
    AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) M.P :=
  (hM.2.1.comp (measurable_fst.comp measurable_snd)).stronglyMeasurable.aestronglyMeasurable

lemma phi_aesm (hM : Standing M κx κz σbar) :
    AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1) M.P :=
  (hM.2.2.1.comp measurable_fst).stronglyMeasurable.aestronglyMeasurable

lemma psi_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖M.ψ o.2.1‖ ≤ κx :=
  Filter.Eventually.of_forall fun o => hM.2.2.2.2.2.2.1 _

lemma phi_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖M.ϕ o.1‖ ≤ κz :=
  Filter.Eventually.of_forall fun o => hM.2.2.2.2.2.2.2.1 _

lemma cme_aesm : AEStronglyMeasurable (cme M) M.P :=
  ((stronglyMeasurable_condExp (m := zSigma) (μ := M.P)
    (f := fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1)).mono (zSigma_le (𝒳 := 𝒳) (𝒵 := 𝒵))).aestronglyMeasurable

lemma cme_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖cme M o‖ ≤ κx :=
  ae_bdd_norm_condExp_of_ae_bdd_norm (psi_bdd M hM)

lemma inner_Sz (hM : Standing M κx κz σbar) (a b : Hz) :
    ⟪a, Sz M b⟫_ℝ = ∫ o, ⟪a, M.ϕ o.1⟫_ℝ * ⟪M.ϕ o.1, b⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (phi_aesm M hM) (phi_aesm M hM)
    (phi_bdd M hM) (phi_bdd M hM)) a b

lemma inner_S (hM : Standing M κx κz σbar) (g : Hz) (x : Hx) :
    ⟪g, S M x⟫_ℝ = ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, x⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (phi_aesm M hM) (psi_aesm M hM)
    (phi_bdd M hM) (psi_bdd M hM)) g x

lemma inner_T (hM : Standing M κx κz σbar) (w x : Hx) :
    ⟪w, T M x⟫_ℝ = ∫ o, ⟪w, cme M o⟫_ℝ * ⟪cme M o, x⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (cme_aesm M) (cme_aesm M)
    (cme_bdd M hM) (cme_bdd M hM)) w x

lemma integrable_psi (hM : Standing M κx κz σbar) :
    Integrable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) M.P := by
  have := hM.1
  exact Integrable.of_bound (psi_aesm M hM) κx (psi_bdd M hM)

lemma inner_cme (hM : Standing M κx κz σbar) (f : Hx) :
    (fun o => ⟪f, cme M o⟫_ℝ) =ᵐ[M.P]
      M.P[fun o => ⟪f, M.ψ o.2.1⟫_ℝ | zSigma] := by
  have := (innerSL ℝ f).comp_condExp_comm (m := zSigma) (integrable_psi M hM)
  simpa [Function.comp_def, cme] using this


lemma T_eq_Sz (hM : Standing M κx κz σbar) {w x : Hx} {uw ux : Hz}
    (hw : M.P[fun o => ⟪w, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪uw, M.ϕ o.1⟫_ℝ)
    (hx : M.P[fun o => ⟪x, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪ux, M.ϕ o.1⟫_ℝ) :
    ⟪w, T M x⟫_ℝ = ⟪uw, Sz M ux⟫_ℝ := by
  rw [inner_T M hM, inner_Sz M hM]
  refine integral_congr_ae ?_
  filter_upwards [(inner_cme M hM w).trans hw, (inner_cme M hM x).trans hx] with o h1 h2
  rw [real_inner_comm x (cme M o), real_inner_comm ux (M.ϕ o.1)]
  rw [h1, h2]

lemma S_eq_Sz (hM : Standing M κx κz σbar) {x : Hx} {ux : Hz}
    (hx : M.P[fun o => ⟪x, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪ux, M.ϕ o.1⟫_ℝ) :
    S M x = Sz M ux := by
  have := hM.1
  refine ext_inner_left ℝ fun g => ?_
  rw [inner_S M hM, inner_Sz M hM]
  have hφm : Measurable fun z : 𝒵 => ⟪g, M.ϕ z⟫_ℝ := (measurable_const.inner hM.2.2.1)
  have hφ : StronglyMeasurable[zSigma] (fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) :=
    (hφm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hfm : AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P :=
    ((measurable_const.inner hM.2.1).comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
  have hφm' : AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) M.P :=
    (hφm.comp measurable_fst).aestronglyMeasurable
  have hf : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P := by
    refine Integrable.of_bound hfm (‖x‖ * κx) (Filter.Eventually.of_forall fun o => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hφf : Integrable ((fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) *
      fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P := by
    refine Integrable.of_bound (hφm'.mul hfm) (‖g‖ * κz * (‖x‖ * κx))
      (Filter.Eventually.of_forall fun o => ?_)
    simp only [Pi.mul_apply, norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by have := hM.2.2.2.2.1; positivity)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
        (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.1 _)
        (norm_nonneg _))
  have e1 : ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, x⟫_ℝ ∂M.P
      = ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪x, M.ψ o.2.1⟫_ℝ ∂M.P := by
    congr 1; ext o; rw [real_inner_comm x (M.ψ o.2.1)]
  rw [e1, integral_mul_condExp hφ hφf hf]
  refine integral_congr_ae ?_
  filter_upwards [hx] with o ho
  rw [ho, real_inner_comm ux]

end Model

section Ops

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
include hM

lemma Sz_sym (a b : Hz) : ⟪Sz M a, b⟫_ℝ = ⟪a, Sz M b⟫_ℝ := by
  rw [real_inner_comm, inner_Sz M hM, inner_Sz M hM]
  congr 1; ext o; rw [real_inner_comm b, real_inner_comm a]; ring

lemma Sz_pos (a : Hz) : 0 ≤ ⟪Sz M a, a⟫_ℝ := by
  rw [Sz_sym M hM, inner_Sz M hM]
  refine integral_nonneg fun o => ?_
  simp only [Pi.zero_apply]
  rw [real_inner_comm (M.ϕ o.1) a]; exact mul_self_nonneg _

lemma T_sym (a b : Hx) : ⟪T M a, b⟫_ℝ = ⟪a, T M b⟫_ℝ := by
  rw [real_inner_comm, inner_T M hM, inner_T M hM]
  congr 1; ext o; rw [real_inner_comm b, real_inner_comm a]; ring

lemma T_pos (a : Hx) : 0 ≤ ⟪T M a, a⟫_ℝ := by
  rw [T_sym M hM, inner_T M hM]
  refine integral_nonneg fun o => ?_
  simp only [Pi.zero_apply]
  rw [real_inner_comm (cme M o) a]; exact mul_self_nonneg _

variable {μ : ℝ} (hμ : 0 < μ)
include hμ

lemma Rz_unit : IsUnit (Sz M + μ • (1 : Hz →L[ℝ] Hz)) := isUnit_add_smul _ (Sz_pos M hM) hμ

lemma Sz_Rz (a : Hz) : Sz M (Rz M μ a) = a - μ • Rz M μ a := by
  have h := inverse_apply_cancel (Rz_unit M hM hμ) a
  rw [eq_sub_iff_add_eq]
  simpa [Rz] using h

lemma Rz_Sz (a : Hz) : Rz M μ (Sz M a) = a - μ • Rz M μ a := by
  have hu := Rz_unit M hM hμ
  unfold Rz
  refine inverse_apply_of_eq hu ?_
  have h := inverse_apply_cancel hu a
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, map_sub, map_smul] at h ⊢
  rw [h]; abel

lemma Rz_sym (a b : Hz) : ⟪Rz M μ a, b⟫_ℝ = ⟪a, Rz M μ b⟫_ℝ := by
  have hu := Rz_unit M hM hμ
  have ha := inverse_apply_cancel hu a
  have hb := inverse_apply_cancel hu b
  unfold Rz
  set a' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) a
  set b' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [Sz_sym M hM]

lemma Rz_pos (a : Hz) : 0 ≤ ⟪Rz M μ a, a⟫_ℝ := by
  have hu := Rz_unit M hM hμ
  have ha := inverse_apply_cancel hu a
  unfold Rz
  set a' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) a
  conv_rhs => rw [← ha]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right]
  have h1 := Sz_pos M hM a'
  rw [real_inner_comm] at h1
  have h2 : 0 ≤ ⟪a', a'⟫_ℝ := real_inner_self_nonneg
  positivity


lemma Tmu_inner (w x : Hx) : ⟪w, Tmu M μ x⟫_ℝ = ⟪S M w, Rz M μ (S M x)⟫_ℝ := by
  unfold Tmu Sstar
  simp [ContinuousLinearMap.adjoint_inner_right]

lemma Tmu_sym (a b : Hx) : ⟪Tmu M μ a, b⟫_ℝ = ⟪a, Tmu M μ b⟫_ℝ := by
  rw [real_inner_comm, Tmu_inner M hM hμ, Tmu_inner M hM hμ, ← Rz_sym M hM hμ, real_inner_comm]

lemma Tmu_pos (a : Hx) : 0 ≤ ⟪Tmu M μ a, a⟫_ℝ := by
  rw [real_inner_comm, Tmu_inner M hM hμ, real_inner_comm]
  exact Rz_pos M hM hμ _



/-- `⟪R y, S_z R y⟫ ≤ ⟪R y, y⟫` since `S_z R = I - μ R`. -/
lemma Rz_quad_le (y : Hz) : ⟪Rz M μ y, Sz M (Rz M μ y)⟫_ℝ ≤ ⟪Rz M μ y, y⟫_ℝ := by
  rw [Sz_Rz M hM hμ, inner_sub_right, inner_smul_right]
  have : 0 ≤ ⟪Rz M μ y, Rz M μ y⟫_ℝ := real_inner_self_nonneg
  nlinarith

/-- `μ ‖R y‖² ≤ ⟪R y, y⟫`. -/
lemma Rz_norm_sq (y : Hz) : μ * ‖Rz M μ y‖ ^ 2 ≤ ⟪Rz M μ y, y⟫_ℝ := by
  have h : (Sz M + μ • (1 : Hz →L[ℝ] Hz)) (Rz M μ y) = y :=
    inverse_apply_cancel (Rz_unit M hM hμ) y
  have h1 := Sz_pos M hM (Rz M μ y)
  have e : ⟪Rz M μ y, (Sz M + μ • (1 : Hz →L[ℝ] Hz)) (Rz M μ y)⟫_ℝ =
      ⟪Sz M (Rz M μ y), Rz M μ y⟫_ℝ + μ * ‖Rz M μ y‖ ^ 2 := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm]
  rw [h] at e
  linarith

/-- Projected bias: `⟪S d, R S d⟫ ≤ κx² ‖d‖²`. -/
lemma proj_bias_le (d : Hx) : ⟪S M d, Rz M μ (S M d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 := by
  have := hM.1
  set y := Rz M μ (S M d)
  have hA : ⟪y, S M d⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ ∂M.P := inner_S M hM y d
  have hQ : ⟪y, Sz M y⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM y y]; congr 1; funext o; rw [real_inner_comm (M.ϕ o.1) y, sq]
  have hle : ⟪y, Sz M y⟫_ℝ ≤ ⟪y, S M d⟫_ℝ := Rz_quad_le M hM hμ (S M d)
  have hm1 : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ) :=
    (measurable_const.inner hM.2.2.1).comp measurable_fst
  have hm2 : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ) :=
    (hM.2.1.inner measurable_const).comp (measurable_fst.comp measurable_snd)
  have hb1 : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪y, M.ϕ o.1⟫_ℝ| ≤ ‖y‖ * κz := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hb2 : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪M.ψ o.2.1, d⟫_ℝ| ≤ κx * ‖d‖ := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hb22 : ∀ o : 𝒵 × 𝒳 × ℝ, ⟪M.ψ o.2.1, d⟫_ℝ ^ 2 ≤ (κx * ‖d‖) ^ 2 := fun o => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 o) 2
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ o, |f o| ≤ C) →
      Integrable f M.P := by
    intro f hf C hb
    refine Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    intro o; rw [Real.norm_eq_abs]; exact hb o
  have iab : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ) M.P := by
    refine intb _ (hm1.mul hm2) (‖y‖ * κz * (κx * ‖d‖)) fun o => ?_
    rw [abs_mul]
    exact mul_le_mul (hb1 o) (hb2 o) (abs_nonneg _) ((abs_nonneg _).trans (hb1 o))
  have ia2 : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ ^ 2) M.P := by
    refine intb _ (hm1.pow_const 2) ((‖y‖ * κz) ^ 2) fun o => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb1 o) 2
  have ib2 : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ ^ 2) M.P := by
    refine intb _ (hm2.pow_const 2) ((κx * ‖d‖) ^ 2) fun o => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 o) 2
  have h2ab : ∫ o, 2 * (⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ) ∂M.P ≤
      ∫ o, (⟪y, M.ϕ o.1⟫_ℝ ^ 2 + ⟪M.ψ o.2.1, d⟫_ℝ ^ 2) ∂M.P :=
    integral_mono (iab.const_mul 2) (ia2.add ib2) fun o => by
      nlinarith [sq_nonneg (⟪y, M.ϕ o.1⟫_ℝ - ⟪M.ψ o.2.1, d⟫_ℝ)]
  have hb2i : ∫ o, ⟪M.ψ o.2.1, d⟫_ℝ ^ 2 ∂M.P ≤ (κx * ‖d‖) ^ 2 := by
    have := integral_mono ib2 (integrable_const ((κx * ‖d‖) ^ 2)) hb22
    simpa [integral_const, probReal_univ] using this
  rw [integral_const_mul, integral_add ia2 ib2, ← hA, ← hQ] at h2ab
  rw [real_inner_comm]
  nlinarith

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

lemma Tml_unit : IsUnit (Tml M μ lam) := isUnit_add_smul _ (Tmu_pos M hM hμ) hlam

lemma Tml_inv (x : Hx) : Tml M μ lam (TmlInv M μ lam x) = x :=
  inverse_apply_cancel (Tml_unit M hM hμ hlam) x

lemma TmlInv_sym (a b : Hx) : ⟪TmlInv M μ lam a, b⟫_ℝ = ⟪a, TmlInv M μ lam b⟫_ℝ := by
  have ha := Tml_inv M hM hμ hlam a
  have hb := Tml_inv M hM hμ hlam b
  set a' := TmlInv M μ lam a
  set b' := TmlInv M μ lam b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [Tml, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [Tmu_sym M hM hμ]

/-- `λ ‖g‖² ≤ ⟪g, h⟫` for `g = T_{μ,λ}^{-1} h`. -/
lemma TmlInv_coercive (h : Hx) :
    lam * ‖TmlInv M μ lam h‖ ^ 2 + ⟪Tmu M μ (TmlInv M μ lam h), TmlInv M μ lam h⟫_ℝ =
      ⟪TmlInv M μ lam h, h⟫_ℝ := by
  have hh := Tml_inv M hM hμ hlam h
  set g := TmlInv M μ lam h
  conv_rhs => rw [← hh]
  simp only [Tml, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm]; ring

lemma TmlInv_norm (h : Hx) : ‖TmlInv M μ lam h‖ ≤ ‖h‖ / lam := by
  have e := TmlInv_coercive M hM hμ hlam h
  have hp := Tmu_pos M hM hμ (TmlInv M μ lam h)
  have hcs := real_inner_le_norm (TmlInv M μ lam h) h
  rw [le_div_iff₀ hlam]
  set t := ‖TmlInv M μ lam h‖
  have ht : 0 ≤ t := norm_nonneg _
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul]; exact norm_nonneg _
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    nlinarith

/-- `⟪q, S_z q⟫ ≤ ‖h‖²/λ` for `q = R S T_{μ,λ}^{-1} h`. -/
lemma quad_q (h : Hx) :
    ⟪Rz M μ (S M (TmlInv M μ lam h)), Sz M (Rz M μ (S M (TmlInv M μ lam h)))⟫_ℝ ≤
      ‖h‖ ^ 2 / lam := by
  set g := TmlInv M μ lam h
  have h1 := Rz_quad_le M hM hμ (S M g)
  have h2 : ⟪Rz M μ (S M g), S M g⟫_ℝ = ⟪Tmu M μ g, g⟫_ℝ := by
    rw [real_inner_comm, Tmu_sym M hM hμ, Tmu_inner M hM hμ]
  have e := TmlInv_coercive M hM hμ hlam h
  have hcs := real_inner_le_norm g h
  have hn := TmlInv_norm M hM hμ hlam h
  have hg0 : 0 ≤ ‖g‖ := norm_nonneg _
  have : ‖g‖ * ‖h‖ ≤ ‖h‖ ^ 2 / lam := by
    calc ‖g‖ * ‖h‖ ≤ ‖h‖ / lam * ‖h‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ = ‖h‖ ^ 2 / lam := by ring
  nlinarith [sq_nonneg ‖g‖]



/-- Pointwise expansion of `⟪U(o), h⟫`. -/
lemma U_inner (h : Hx) (o : 𝒵 × 𝒳 × ℝ) :
    ⟪U M μ lam o, h⟫_ℝ =
      (⟪M.ψ o.2.1, M.h0 - hml M μ lam⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ -
        ⟪S M (M.h0 - hml M μ lam), Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ) +
      (⟪M.ψ o.2.1, TmlInv M μ lam h⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ -
        ⟪Rz M μ (S M (M.h0 - hml M μ lam)), S M (TmlInv M μ lam h)⟫_ℝ) +
      (⟪Sz M (Rz M μ (S M (M.h0 - hml M μ lam))), Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ -
        ⟪M.ϕ o.1, Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ *
          ⟪M.ϕ o.1, Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ) +
      resid M o * ⟪M.ϕ o.1, Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ := by
  set d := M.h0 - hml M μ lam
  set g := TmlInv M μ lam h
  have hR := Rz_sym M hM hμ
  have t1 : ⟪(Sstar M ∘L Rz M μ ∘L (outer (M.ϕ o.1) (M.ψ o.2.1) - S M)) d, g⟫_ℝ =
      ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M g)⟫_ℝ - ⟪S M d, Rz M μ (S M g)⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, Sstar, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.sub_apply]
    rw [hR, inner_sub_left, outer_apply, inner_smul_left, RCLike.conj_to_real]
  have t2 : ⟪ContinuousLinearMap.adjoint
      (Sstar M ∘L Rz M μ ∘L (outer (M.ϕ o.1) (M.ψ o.2.1) - S M)) d, g⟫_ℝ =
      ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ - ⟪Rz M μ (S M d), S M g⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.comp_apply, Sstar, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply]
    rw [← hR, inner_sub_right, outer_apply, inner_smul_right, real_inner_comm (M.ϕ o.1)]
  have t3 : ⟪(Sstar M ∘L Rz M μ ∘L (Sz M - outer (M.ϕ o.1) (M.ϕ o.1)) ∘L Rz M μ ∘L S M) d, g⟫_ℝ =
      ⟪Sz M (Rz M μ (S M d)), Rz M μ (S M g)⟫_ℝ -
        ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M g)⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, Sstar, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.sub_apply]
    rw [hR, inner_sub_left, outer_apply, inner_smul_left, RCLike.conj_to_real]
  have t4 : ⟪Sstar M (Rz M μ (resid M o • M.ϕ o.1)), g⟫_ℝ =
      resid M o * ⟪M.ϕ o.1, Rz M μ (S M g)⟫_ℝ := by
    rw [Sstar, ContinuousLinearMap.adjoint_inner_left, hR, inner_smul_left, RCLike.conj_to_real]
  have hU : U M μ lam o = TmlInv M μ lam
      (((Sstar M ∘L Rz M μ ∘L (outer (M.ϕ o.1) (M.ψ o.2.1) - S M)) +
        ContinuousLinearMap.adjoint (Sstar M ∘L Rz M μ ∘L (outer (M.ϕ o.1) (M.ψ o.2.1) - S M)) +
        (Sstar M ∘L Rz M μ ∘L (Sz M - outer (M.ϕ o.1) (M.ϕ o.1)) ∘L Rz M μ ∘L S M)) d) +
      TmlInv M μ lam (Sstar M (Rz M μ (resid M o • M.ϕ o.1))) := rfl
  rw [hU, inner_add_left, TmlInv_sym M hM hμ hlam, TmlInv_sym M hM hμ hlam,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_left, inner_add_left,
    t1, t2, t3, t4]

end Ops

lemma var_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    ∫ o, (X o - ∫ o', X o' ∂P) ^ 2 ∂P ≤ ∫ o, X o ^ 2 ∂P := by
  have h1 := variance_eq_integral hX.aemeasurable
  have h2 := variance_eq_sub hX
  rw [h1] at h2
  simp only [Pi.pow_apply] at h2
  rw [h2]; nlinarith [sq_nonneg (∫ o, X o ∂P)]



section Core

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ : ℝ} (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam)
include hM hμ hlam

lemma sq_bdd {f : 𝒵 × 𝒳 × ℝ → ℝ} {C : ℝ} (hb : ∀ᵐ o ∂M.P, |f o| ≤ C) :
    ∀ᵐ o ∂M.P, |f o ^ 2| ≤ C ^ 2 := by
  filter_upwards [hb] with o ho
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ho 2

/-- Lemma D.1 (covariance upper bound), operator-norm form with explicit bias terms. -/
lemma cov_core (h : Hx) :
    ⟪h, SigmaU M μ lam h⟫_ℝ ≤ 4 * (‖h‖ ^ 2 / lam) *
      (κx ^ 2 * ‖M.h0 - hml M μ lam‖ ^ 2 + κz ^ 2 * (κx ^ 2 * ‖M.h0 - hml M μ lam‖ ^ 2 / μ) +
        σbar ^ 2 + κx ^ 2 * (κx ^ 2 * ‖M.h0 - hml M μ lam‖ ^ 2) / lam) := by
  haveI := hM.1
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM μ lam hμ hlam
  have hint := integrable_outer M.P hUm hUm haU haU
  rw [SigmaU, inner_integral_outer M.P hint h h]
  have hM' := hM
  obtain ⟨_, hψm, hϕm, hκx, hκz, hσ, hψb, hϕb, -, -, hres, -⟩ := hM'
  set d := M.h0 - hml M μ lam with hd
  set g := TmlInv M μ lam h with hg
  set q := Rz M μ (S M g) with hq
  set p := Rz M μ (S M d) with hp
  have mφ : ∀ v : Hz, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, v⟫_ℝ) := fun v =>
    (hϕm.comp measurable_fst).inner measurable_const
  have mψ : ∀ v : Hx, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, v⟫_ℝ) := fun v =>
    (hψm.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have mres : Measurable (resid M) := by
    show Measurable fun o : 𝒵 × 𝒳 × ℝ => o.2.2 - ⟪M.h0, M.ψ o.2.1⟫_ℝ
    exact (measurable_snd.comp measurable_snd).sub
      (measurable_const.inner (hψm.comp (measurable_fst.comp measurable_snd)))
  have bφ : ∀ (v : Hz), ∀ᵐ o ∂M.P, |⟪M.ϕ o.1, v⟫_ℝ| ≤ κz * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hϕb _) (norm_nonneg _))
  have bψ : ∀ (v : Hx), ∀ᵐ o ∂M.P, |⟪M.ψ o.2.1, v⟫_ℝ| ≤ κx * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hψb _) (norm_nonneg _))
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      Integrable f M.P := fun f hf C hb =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have memb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      MemLp f 2 M.P := fun f hf C hb =>
    MemLp.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have mulb : ∀ {f1 f2 : 𝒵 × 𝒳 × ℝ → ℝ} {C1 C2 : ℝ}, (∀ᵐ o ∂M.P, |f1 o| ≤ C1) →
      (∀ᵐ o ∂M.P, |f2 o| ≤ C2) → ∀ᵐ o ∂M.P, |f1 o * f2 o| ≤ C1 * C2 := by
    intro f1 f2 C1 C2 h1 h2
    filter_upwards [h1, h2] with o o1 o2
    rw [abs_mul]; exact mul_le_mul o1 o2 (abs_nonneg _) ((abs_nonneg _).trans o1)
  -- the four summands
  set X1 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX1
  set X2 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ with hX2
  set X3 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX3
  set X4 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => resid M o * ⟪M.ϕ o.1, q⟫_ℝ with hX4
  have m1 : Measurable X1 := (mψ d).mul (mφ q)
  have m2 : Measurable X2 := (mψ g).mul (mφ p)
  have m3 : Measurable X3 := (mφ p).mul (mφ q)
  have m4 : Measurable X4 := mres.mul (mφ q)
  have b1 : ∀ᵐ o ∂M.P, |X1 o| ≤ κx * ‖d‖ * (κz * ‖q‖) := mulb (bψ d) (bφ q)
  have b2 : ∀ᵐ o ∂M.P, |X2 o| ≤ κx * ‖g‖ * (κz * ‖p‖) := mulb (bψ g) (bφ p)
  have b3 : ∀ᵐ o ∂M.P, |X3 o| ≤ κz * ‖p‖ * (κz * ‖q‖) := mulb (bφ p) (bφ q)
  have b4 : ∀ᵐ o ∂M.P, |X4 o| ≤ σbar * (κz * ‖q‖) := mulb hres (bφ q)
  have hc1 : ⟪S M d, q⟫_ℝ = ∫ o, X1 o ∂M.P := by
    rw [real_inner_comm, inner_S M hM q d]
    congr 1; funext o; rw [hX1]; simp only; rw [real_inner_comm q (M.ϕ o.1)]; ring
  have hc2 : ⟪p, S M g⟫_ℝ = ∫ o, X2 o ∂M.P := by
    rw [inner_S M hM p g]
    congr 1; funext o; rw [hX2]; simp only; rw [real_inner_comm p (M.ϕ o.1)]; ring
  have hc3 : ⟪Sz M p, q⟫_ℝ = ∫ o, X3 o ∂M.P := by
    rw [Sz_sym M hM, inner_Sz M hM p q]
    congr 1; funext o; rw [hX3]; simp only; rw [real_inner_comm p (M.ϕ o.1)]
  have hQ : ⟪q, Sz M q⟫_ℝ = ∫ o, ⟪M.ϕ o.1, q⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM q q]
    congr 1; funext o; rw [real_inner_comm q (M.ϕ o.1), sq]
  have hP : ⟪p, Sz M p⟫_ℝ = ∫ o, ⟪M.ϕ o.1, p⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM p p]
    congr 1; funext o; rw [real_inner_comm p (M.ϕ o.1), sq]
  -- pointwise bound
  have hpt : ∀ o, ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ ≤
      4 * ((X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
        (X3 o - ∫ o, X3 o ∂M.P) ^ 2 + X4 o ^ 2) := by
    intro o
    rw [real_inner_comm (U M μ lam o) h, U_inner M hM hμ hlam h o, ← hc1, ← hc2, ← hc3]
    simp only [hX1, hX2, hX3, hX4]
    set A := ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ - ⟪S M d, q⟫_ℝ
    set B := ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ - ⟪p, S M g⟫_ℝ
    set Cc := ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ - ⟪Sz M p, q⟫_ℝ
    set D := resid M o * ⟪M.ϕ o.1, q⟫_ℝ
    have : ⟪Sz M p, q⟫_ℝ - ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ = -Cc := by simp only [Cc]; ring
    rw [this]
    nlinarith [sq_nonneg (A - B), sq_nonneg (A + Cc), sq_nonneg (A - D), sq_nonneg (B + Cc),
      sq_nonneg (B - D), sq_nonneg (Cc + D)]
  have hnn : ∀ o, 0 ≤ ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ := fun o => by
    rw [real_inner_comm h]; exact mul_self_nonneg _
  -- integrability of the dominating terms
  have iv : ∀ (X : 𝒵 × 𝒳 × ℝ → ℝ), Measurable X → ∀ C, (∀ᵐ o ∂M.P, |X o| ≤ C) →
      Integrable (fun o => (X o - ∫ o, X o ∂M.P) ^ 2) M.P := by
    intro X hX C hb
    refine intb _ ((hX.sub measurable_const).pow_const 2) ((C + |∫ o, X o ∂M.P|) ^ 2) ?_
    refine sq_bdd M hM hμ hlam ?_
    filter_upwards [hb] with o ho
    exact (abs_sub _ _).trans (by linarith)
  have i1 := iv X1 m1 _ b1
  have i2 := iv X2 m2 _ b2
  have i3 := iv X3 m3 _ b3
  have i4 : Integrable (fun o => X4 o ^ 2) M.P := intb _ (m4.pow_const 2) _ (sq_bdd M hM hμ hlam b4)
  have i12 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2)
      M.P := i1.add i2
  have i123 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
      (X3 o - ∫ o, X3 o ∂M.P) ^ 2) M.P := i12.add i3
  have iS : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
      (X3 o - ∫ o, X3 o ∂M.P) ^ 2 + X4 o ^ 2) M.P := i123.add i4
  have hmain := integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
    (iS.const_mul 4) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3,
    integral_add i1 i2] at hmain
  -- variance bounds
  have v1 := var_le M.P X1 (memb _ m1 _ b1)
  have v2 := var_le M.P X2 (memb _ m2 _ b2)
  have v3 := var_le M.P X3 (memb _ m3 _ b3)
  -- second-moment bounds
  have iq : Integrable (fun o => ⟪M.ϕ o.1, q⟫_ℝ ^ 2) M.P :=
    intb _ ((mφ q).pow_const 2) _ (sq_bdd M hM hμ hlam (bφ q))
  have ip : Integrable (fun o => ⟪M.ϕ o.1, p⟫_ℝ ^ 2) M.P :=
    intb _ ((mφ p).pow_const 2) _ (sq_bdd M hM hμ hlam (bφ p))
  have smb : ∀ {f F : 𝒵 × 𝒳 × ℝ → ℝ} {c : ℝ}, (∀ᵐ o ∂M.P, |f o| ≤ c) →
      ∀ᵐ o ∂M.P, (f o * F o) ^ 2 ≤ c ^ 2 * F o ^ 2 := by
    intro f F c hf
    filter_upwards [hf] with o ho
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ho 2)
      (sq_nonneg _)
  have s1 : ∫ o, X1 o ^ 2 ∂M.P ≤ (κx * ‖d‖) ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m1.pow_const 2) _ (sq_bdd M hM hμ hlam b1))
      (iq.const_mul _) (smb (bψ d))
  have s2 : ∫ o, X2 o ^ 2 ∂M.P ≤ (κx * ‖g‖) ^ 2 * ⟪p, Sz M p⟫_ℝ := by
    rw [hP, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m2.pow_const 2) _ (sq_bdd M hM hμ hlam b2))
      (ip.const_mul _) (smb (bψ g))
  have s3 : ∫ o, X3 o ^ 2 ∂M.P ≤ (κz * ‖p‖) ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m3.pow_const 2) _ (sq_bdd M hM hμ hlam b3))
      (iq.const_mul _) (smb (bφ p))
  have s4 : ∫ o, X4 o ^ 2 ∂M.P ≤ σbar ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae i4 (iq.const_mul _) (smb hres)
  -- operator bounds
  have hQq : ⟪q, Sz M q⟫_ℝ ≤ ‖h‖ ^ 2 / lam := quad_q M hM hμ hlam h
  have hQ0 : 0 ≤ ⟪q, Sz M q⟫_ℝ := by rw [← Sz_sym M hM]; exact Sz_pos M hM q
  have hPp : ⟪p, Sz M p⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 := by
    have h1 := Rz_quad_le M hM hμ (S M d)
    have h2 := proj_bias_le M hM hμ d
    rw [real_inner_comm] at h2
    linarith
  have hP0 : 0 ≤ ⟪p, Sz M p⟫_ℝ := by rw [← Sz_sym M hM]; exact Sz_pos M hM p
  have hpn : ‖p‖ ^ 2 ≤ κx ^ 2 * ‖d‖ ^ 2 / μ := by
    have h1 := Rz_norm_sq M hM hμ (S M d)
    have h2 := proj_bias_le M hM hμ d
    rw [real_inner_comm] at h2
    rw [le_div_iff₀ hμ]; linarith
  have hgn : ‖g‖ ^ 2 ≤ ‖h‖ ^ 2 / lam ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (TmlInv_norm M hM hμ hlam h) 2
    rwa [div_pow] at this
  -- combine
  have hk1 : (κx * ‖d‖) ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ (‖h‖ ^ 2 / lam) * (κx ^ 2 * ‖d‖ ^ 2) := by
    rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right hQq (by positivity)
  have hk2 : (κx * ‖g‖) ^ 2 * ⟪p, Sz M p⟫_ℝ ≤
      (‖h‖ ^ 2 / lam) * (κx ^ 2 * (κx ^ 2 * ‖d‖ ^ 2) / lam) := by
    rw [mul_pow]
    calc κx ^ 2 * ‖g‖ ^ 2 * ⟪p, Sz M p⟫_ℝ ≤ κx ^ 2 * (‖h‖ ^ 2 / lam ^ 2) * (κx ^ 2 * ‖d‖ ^ 2) := by
          gcongr
      _ = (‖h‖ ^ 2 / lam) * (κx ^ 2 * (κx ^ 2 * ‖d‖ ^ 2) / lam) := by
          field_simp
  have hk3 : (κz * ‖p‖) ^ 2 * ⟪q, Sz M q⟫_ℝ ≤
      (‖h‖ ^ 2 / lam) * (κz ^ 2 * (κx ^ 2 * ‖d‖ ^ 2 / μ)) := by
    rw [mul_pow]
    calc κz ^ 2 * ‖p‖ ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ κz ^ 2 * (κx ^ 2 * ‖d‖ ^ 2 / μ) * (‖h‖ ^ 2 / lam) := by
          gcongr
      _ = _ := by ring
  have hk4 : σbar ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ (‖h‖ ^ 2 / lam) * σbar ^ 2 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hQq (sq_nonneg _)
  calc ∫ o, ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ ∂M.P
      ≤ 4 * (∫ o, (X1 o - ∫ o, X1 o ∂M.P) ^ 2 ∂M.P + ∫ o, (X2 o - ∫ o, X2 o ∂M.P) ^ 2 ∂M.P +
        ∫ o, (X3 o - ∫ o, X3 o ∂M.P) ^ 2 ∂M.P + ∫ o, X4 o ^ 2 ∂M.P) := hmain
    _ ≤ 4 * ((‖h‖ ^ 2 / lam) * (κx ^ 2 * ‖d‖ ^ 2) +
        (‖h‖ ^ 2 / lam) * (κx ^ 2 * (κx ^ 2 * ‖d‖ ^ 2) / lam) +
        (‖h‖ ^ 2 / lam) * (κz ^ 2 * (κx ^ 2 * ‖d‖ ^ 2 / μ)) + (‖h‖ ^ 2 / lam) * σbar ^ 2) := by
        gcongr
        · exact v1.trans (s1.trans hk1)
        · exact v2.trans (s2.trans hk2)
        · exact v3.trans (s3.trans hk3)
        · exact s4.trans hk4
    _ = _ := by ring

end Core

lemma specConst_nonneg {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : 0 ≤ specConst ν := by
  unfold specConst
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h0 _)

lemma specConst_le_one {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : specConst ν ≤ 1 := by
  unfold specConst
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - ν) (w₂ := ν) (p₁ := 1 - ν) (p₂ := ν)
    (by linarith) h0 (by linarith) h0 (by ring)
  nlinarith
section D2General

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma int_sq {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (hX : AEStronglyMeasurable X P)
    {C : ℝ} (hb : ∀ᵐ o ∂P, ‖X o‖ ≤ C) : Integrable (fun o => ‖X o‖ ^ 2) P := by
  refine Integrable.of_bound (C := C ^ 2) (hX.norm.pow 2) ?_
  filter_upwards [hb] with o ho
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) ho 2

lemma int_sq_sub {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (hX : AEStronglyMeasurable X P)
    {C : ℝ} (hb : ∀ᵐ o ∂P, ‖X o‖ ≤ C) (c : E) : Integrable (fun o => ‖X o - c‖ ^ 2) P := by
  refine int_sq (C := C + ‖c‖) (hX.sub aestronglyMeasurable_const) ?_
  filter_upwards [hb] with o ho
  exact (norm_sub_le _ _).trans (by linarith)

/-- Centering reduces the second moment: `E‖Y - EY‖² ≤ E‖Y‖²`, with `EY` given weakly. -/
lemma center_le (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → E}
    (hY : AEStronglyMeasurable Y P) {C : ℝ} (hb : ∀ᵐ o ∂P, ‖Y o‖ ≤ C) (c : E)
    (hc : ∀ h, ⟪c, h⟫_ℝ = ∫ o, ⟪Y o, h⟫_ℝ ∂P) :
    ∫ o, ‖Y o - c‖ ^ 2 ∂P ≤ ∫ o, ‖Y o‖ ^ 2 ∂P := by
  have hYi : Integrable Y P := Integrable.of_bound hY C hb
  have h1 := int_sq hY hb
  have h2 : Integrable (fun o => ⟪Y o, c⟫_ℝ) P := hYi.inner_const c
  have e : ∀ o, ‖Y o - c‖ ^ 2 = ‖Y o‖ ^ 2 - 2 * ⟪Y o, c⟫_ℝ + ‖c‖ ^ 2 :=
    fun o => norm_sub_sq_real _ _
  simp_rw [e]
  have i3 : Integrable (fun o => ‖Y o‖ ^ 2 - 2 * ⟪Y o, c⟫_ℝ) P := h1.sub (h2.const_mul 2)
  rw [integral_add i3 (integrable_const _), integral_sub h1 (h2.const_mul 2),
    integral_const, integral_const_mul, ← hc c, real_inner_self_eq_norm_sq]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg ‖c‖]

end D2General

section D2Def

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]

/-- `V = T_{μ,λ}^{-1} S* (S_z + μ)^{-1}`. -/
noncomputable def Vop (M : KIVModel 𝒵 𝒳 Hx Hz) (μ lam : ℝ) : Hz →L[ℝ] Hx :=
  TmlInv M μ lam ∘L Sstar M ∘L Rz M μ

end D2Def

section D2

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ : ℝ} (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam)
include hM hμ hlam

lemma V_inner (z : Hz) (h : Hx) :
    ⟪Vop M μ lam z, h⟫_ℝ = ⟪z, Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ := by
  show ⟪TmlInv M μ lam (Sstar M (Rz M μ z)), h⟫_ℝ = _
  rw [TmlInv_sym M hM hμ hlam, Sstar, ContinuousLinearMap.adjoint_inner_left, Rz_sym M hM hμ]

lemma Vphi_meas : Measurable (fun o : 𝒵 × 𝒳 × ℝ => Vop M μ lam (M.ϕ o.1)) :=
  (Vop M μ lam).continuous.measurable.comp (hM.2.2.1.comp measurable_fst)

lemma Vphi_bdd (o : 𝒵 × 𝒳 × ℝ) : ‖Vop M μ lam (M.ϕ o.1)‖ ≤ ‖Vop M μ lam‖ * κz :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _) (norm_nonneg _))

lemma mt_op_eq : TmlInv M μ lam ∘L Sstar M ∘L Rz M μ ∘L Sz M ∘L Rz M μ ∘L S M ∘L TmlInv M μ lam
    = ∫ o, outer (Vop M μ lam (M.ϕ o.1)) (Vop M μ lam (M.ϕ o.1)) ∂M.P := by
  haveI := hM.1
  have hm : AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => Vop M μ lam (M.ϕ o.1)) M.P :=
    (Vphi_meas M hM hμ hlam).aestronglyMeasurable
  have hb := Filter.Eventually.of_forall (f := ae M.P) (Vphi_bdd M hM hμ hlam)
  have hint := integrable_outer M.P hm hm hb hb
  ext x
  refine ext_inner_left ℝ fun h => ?_
  rw [inner_integral_outer M.P hint h x]
  show ⟪h, Vop M μ lam (Sz M (Rz M μ (S M (TmlInv M μ lam x))))⟫_ℝ = _
  rw [real_inner_comm (Vop M μ lam _) h, V_inner M hM hμ hlam,
    real_inner_comm _ (Sz M _), inner_Sz M hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  simp only
  rw [real_inner_comm (Vop M μ lam _) h, V_inner M hM hμ hlam, V_inner M hM hμ hlam,
    real_inner_comm (M.ϕ o.1) (Rz M μ (S M (TmlInv M μ lam h)))]

lemma mt_le : mtilde M μ lam ≤ ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P := by
  haveI := hM.1
  rw [mtilde, mt_op_eq M hM hμ hlam]
  exact posTrace_cov_le M.P _ (Vphi_meas M hM hμ hlam).aestronglyMeasurable
    (int_sq (Vphi_meas M hM hμ hlam).aestronglyMeasurable
      (Filter.Eventually.of_forall (Vphi_bdd M hM hμ hlam)))

lemma resid_meas : Measurable (resid M) :=
  (measurable_snd.comp measurable_snd).sub
    (measurable_const.inner (hM.2.1.comp (measurable_fst.comp measurable_snd)))

/-- Step for `Σ₂₂`: the noise part has second moment at least `σ̲² E‖Vϕ(Z)‖²`. -/
lemma noise_lb {σlow : ℝ} (hNF : NoiseFloor M σlow) :
    σlow ^ 2 * ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P ≤
      ∫ o, ‖resid M o • Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P := by
  haveI := hM.1
  set g : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 with hg
  have hgm : Measurable fun z : 𝒵 => ‖Vop M μ lam (M.ϕ z)‖ ^ 2 :=
    ((Vop M μ lam).continuous.measurable.comp hM.2.2.1).norm.pow_const 2
  have hφ : StronglyMeasurable[zSigma] g :=
    (hgm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hgae : AEStronglyMeasurable g M.P := (hgm.comp measurable_fst).aestronglyMeasurable
  have hgb : ∀ᵐ o ∂M.P, ‖g o‖ ≤ (‖Vop M μ lam‖ * κz) ^ 2 :=
    Filter.Eventually.of_forall fun o => by
      rw [hg, Real.norm_eq_abs, abs_pow, abs_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (Vphi_bdd M hM hμ hlam o) 2
  have hr2 : Integrable (fun o => resid M o ^ 2) M.P := by
    refine Integrable.of_bound ((resid_meas M hM hμ hlam).pow_const 2).aestronglyMeasurable
      (σbar ^ 2) ?_
    filter_upwards [hM.2.2.2.2.2.2.2.2.2.2.1] with o ho
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ho 2
  have hgi : Integrable g M.P := Integrable.of_bound hgae _ hgb
  have hgr : Integrable (g * fun o => resid M o ^ 2) M.P := hr2.bdd_mul hgae hgb
  have hgc : Integrable (fun o => g o * (M.P[fun o => resid M o ^ 2 | zSigma]) o) M.P :=
    integrable_condExp.bdd_mul hgae hgb
  have e1 : ∫ o, ‖resid M o • Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P =
      ∫ o, g o * (fun o => resid M o ^ 2) o ∂M.P := by
    congr 1; ext o
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  calc σlow ^ 2 * ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P = ∫ o, σlow ^ 2 * g o ∂M.P :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ o, g o * (M.P[fun o => resid M o ^ 2 | zSigma]) o ∂M.P := by
        refine integral_mono_ae (hgi.const_mul _) hgc ?_
        filter_upwards [hNF.2] with o ho
        have : 0 ≤ g o := by positivity
        nlinarith
    _ = ∫ o, g o * (fun o => resid M o ^ 2) o ∂M.P := (integral_mul_condExp hφ hgr hr2).symm
    _ = _ := e1.symm

lemma e_Mi (o : 𝒵 × 𝒳 × ℝ) (d : Hx) :
    TmlInv M μ lam (Mi M μ o d) =
      ⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d) := by
  show TmlInv M μ lam (Sstar M (Rz M μ (outer (M.ϕ o.1) (M.ψ o.2.1) d - S M d))) = _
  rw [outer_apply, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul]
  rfl

lemma adj_Mi (o : 𝒵 × 𝒳 × ℝ) (d : Hx) :
    ContinuousLinearMap.adjoint (Mi M μ o) d =
      ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • M.ψ o.2.1 - Sstar M (Rz M μ (S M d)) := by
  refine ext_inner_right ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have e : Mi M μ o x = Sstar M (Rz M μ (⟪M.ψ o.2.1, x⟫_ℝ • M.ϕ o.1 - S M x)) := by
    show Sstar M (Rz M μ (outer (M.ϕ o.1) (M.ψ o.2.1) x - S M x)) = _
    rw [outer_apply]
  rw [e, Sstar, ContinuousLinearMap.adjoint_inner_right, ← Rz_sym M hM hμ, inner_sub_right,
    inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (M.ϕ o.1)]
  ring

lemma e_adj (o : 𝒵 × 𝒳 × ℝ) (d : Hx) :
    TmlInv M μ lam (ContinuousLinearMap.adjoint (Mi M μ o) d) =
      ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) -
        TmlInv M μ lam (Sstar M (Rz M μ (S M d))) := by
  rw [adj_Mi M hM hμ hlam, map_sub, map_smul]

lemma e_Ni (o : 𝒵 × 𝒳 × ℝ) (d : Hx) :
    TmlInv M μ lam (Ni M μ o d) =
      Vop M μ lam (Sz M (Rz M μ (S M d))) -
        ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • Vop M μ lam (M.ϕ o.1) := by
  show TmlInv M μ lam (Sstar M (Rz M μ (Sz M (Rz M μ (S M d)) -
    outer (M.ϕ o.1) (M.ϕ o.1) (Rz M μ (S M d))))) = _
  rw [outer_apply, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul]
  rfl

lemma U_decomp (o : 𝒵 × 𝒳 × ℝ) :
    U M μ lam o =
      (⟪M.ψ o.2.1, M.h0 - hml M μ lam⟫_ℝ • Vop M μ lam (M.ϕ o.1) -
          Vop M μ lam (S M (M.h0 - hml M μ lam))) +
        (⟪M.ϕ o.1, Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) -
          TmlInv M μ lam (Sstar M (Rz M μ (S M (M.h0 - hml M μ lam))))) +
        (Vop M μ lam (Sz M (Rz M μ (S M (M.h0 - hml M μ lam)))) -
          ⟪M.ϕ o.1, Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ • Vop M μ lam (M.ϕ o.1)) +
        resid M o • Vop M μ lam (M.ϕ o.1) := by
  have hU : U M μ lam o = TmlInv M μ lam (Mi M μ o (M.h0 - hml M μ lam)) +
      TmlInv M μ lam (ContinuousLinearMap.adjoint (Mi M μ o) (M.h0 - hml M μ lam)) +
      TmlInv M μ lam (Ni M μ o (M.h0 - hml M μ lam)) +
      TmlInv M μ lam (Sstar M (Rz M μ (resid M o • M.ϕ o.1))) := by
    simp only [U, ContinuousLinearMap.add_apply, map_add]
  have e4 : TmlInv M μ lam (Sstar M (Rz M μ (resid M o • M.ϕ o.1))) =
      resid M o • Vop M μ lam (M.ϕ o.1) := by
    rw [map_smul, map_smul, map_smul]; rfl
  rw [hU, e_Mi M hM hμ hlam, e_adj M hM hμ hlam, e_Ni M hM hμ hlam, e4]

/-- weak mean identities -/
lemma w1 (d : Hx) (h : Hx) : ⟪Vop M μ lam (S M d), h⟫_ℝ =
    ∫ o, ⟪⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1), h⟫_ℝ ∂M.P := by
  rw [V_inner M hM hμ hlam, real_inner_comm, inner_S M hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  simp only
  rw [inner_smul_left, RCLike.conj_to_real, V_inner M hM hμ hlam,
    real_inner_comm (M.ϕ o.1) (Rz M μ (S M (TmlInv M μ lam h))), real_inner_comm d]
  ring

lemma w2 (p : Hz) (h : Hx) : ⟪TmlInv M μ lam (Sstar M p), h⟫_ℝ =
    ∫ o, ⟪⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1), h⟫_ℝ ∂M.P := by
  rw [TmlInv_sym M hM hμ hlam, Sstar, ContinuousLinearMap.adjoint_inner_left, inner_S M hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  simp only
  rw [inner_smul_left, RCLike.conj_to_real, TmlInv_sym M hM hμ hlam, real_inner_comm p]

lemma w3 (p : Hz) (h : Hx) : ⟪Vop M μ lam (Sz M p), h⟫_ℝ =
    ∫ o, ⟪⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1), h⟫_ℝ ∂M.P := by
  rw [V_inner M hM hμ hlam, Sz_sym M hM, inner_Sz M hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  simp only
  rw [inner_smul_left, RCLike.conj_to_real, V_inner M hM hμ hlam, real_inner_comm p]

end D2


section UNorm

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ : ℝ} (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam)
include hM hμ hlam

/-- `‖T_{μ,λ}^{-1} S* (S_z+μ)^{-1} y‖ ≤ ‖y‖ / (2 √(λμ))` (the operator bound behind Lemma D.6). -/
lemma V_norm_le (y : Hz) : ‖Vop M μ lam y‖ ≤ ‖y‖ / (2 * Real.sqrt (lam * μ)) := by
  set g := Vop M μ lam y with hg
  have hcoer := TmlInv_coercive M hM hμ hlam (Sstar M (Rz M μ y))
  have hg' : TmlInv M μ lam (Sstar M (Rz M μ y)) = g := rfl
  rw [hg'] at hcoer
  have e1 : ⟪g, Sstar M (Rz M μ y)⟫_ℝ = ⟪Rz M μ y, S M g⟫_ℝ := by
    rw [real_inner_comm, Sstar, ContinuousLinearMap.adjoint_inner_left]
  have e2 : ⟪Tmu M μ g, g⟫_ℝ = ⟪Rz M μ (S M g), S M g⟫_ℝ := by
    rw [real_inner_comm, Tmu_inner M hM hμ, real_inner_comm]
  set A := ⟪Rz M μ (S M g), S M g⟫_ℝ with hA
  set q := ⟪Rz M μ y, y⟫_ℝ with hq
  set t := ⟪Rz M μ y, S M g⟫_ℝ with ht
  have hA0 : 0 ≤ A := Rz_pos M hM hμ _
  have hq0 : 0 ≤ q := Rz_pos M hM hμ _
  have hcs : t ^ 2 ≤ q * A := cs_pos (Rz M μ) (Rz_pos M hM hμ) (Rz_sym M hM hμ) y (S M g)
  have hsum : lam * ‖g‖ ^ 2 + A = t := by rw [← e1, ← e2]; exact hcoer
  have hkey : lam * ‖g‖ ^ 2 ≤ q / 4 := by
    rcases eq_or_lt_of_le hA0 with h0 | h0
    · rw [← h0] at hcs hsum
      have : t = 0 := by nlinarith [sq_nonneg t]
      nlinarith
    · nlinarith [sq_nonneg (t - 2 * A)]
  have hRy : μ * ‖Rz M μ y‖ ^ 2 ≤ q := Rz_norm_sq M hM hμ y
  have hqle : q ≤ ‖Rz M μ y‖ * ‖y‖ := real_inner_le_norm _ _
  have hq2 : q ≤ ‖y‖ ^ 2 / μ := by
    rw [le_div_iff₀ hμ]
    have h1 : μ * ‖Rz M μ y‖ ≤ ‖y‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (Rz M μ y)) with h | h
      · rw [← h]; simp
      · nlinarith
    nlinarith [norm_nonneg (Rz M μ y), norm_nonneg y]
  have hg2 : ‖g‖ ^ 2 ≤ (‖y‖ / (2 * Real.sqrt (lam * μ))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ (by positivity)]
    have : lam * ‖g‖ ^ 2 ≤ ‖y‖ ^ 2 / μ / 4 := hkey.trans (by linarith)
    rw [div_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hg2

omit hμ hlam in
lemma S_norm_le (d : Hx) : ‖S M d‖ ≤ κx * κz * ‖d‖ := by
  haveI := hM.1
  have hb : ∀ o : 𝒵 × 𝒳 × ℝ, ‖outer (M.ϕ o.1) (M.ψ o.2.1)‖ ≤ κz * κx := fun o =>
    (norm_outer_le _ _).trans (mul_le_mul (hM.2.2.2.2.2.2.2.1 _) (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _) hM.2.2.2.2.1.le)
  have hS : ‖S M‖ ≤ κz * κx := by
    unfold S
    have := norm_integral_le_of_norm_le_const (μ := M.P) (Filter.Eventually.of_forall hb)
    simpa using this
  calc ‖S M d‖ ≤ ‖S M‖ * ‖d‖ := (S M).le_opNorm d
    _ ≤ κz * κx * ‖d‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
    _ = κx * κz * ‖d‖ := by ring

omit hμ hlam in
lemma Sz_norm_le (a : Hz) : ‖Sz M a‖ ≤ κz ^ 2 * ‖a‖ := by
  haveI := hM.1
  have hb : ∀ o : 𝒵 × 𝒳 × ℝ, ‖outer (M.ϕ o.1) (M.ϕ o.1)‖ ≤ κz ^ 2 := fun o =>
    (norm_outer_le _ _).trans (by
      rw [sq]; exact mul_le_mul (hM.2.2.2.2.2.2.2.1 _) (hM.2.2.2.2.2.2.2.1 _)
        (norm_nonneg _) hM.2.2.2.2.1.le)
  have hS : ‖Sz M‖ ≤ κz ^ 2 := by
    unfold Sz
    have := norm_integral_le_of_norm_le_const (μ := M.P) (Filter.Eventually.of_forall hb)
    simpa using this
  exact ((Sz M).le_opNorm a).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))

omit hlam in
lemma RzS_norm_le (d : Hx) : ‖Rz M μ (S M d)‖ ≤ κx * ‖d‖ / Real.sqrt μ := by
  have h1 := Rz_norm_sq M hM hμ (S M d)
  have h2 := proj_bias_le M hM hμ d
  rw [real_inner_comm] at h2
  have h3 : ‖Rz M μ (S M d)‖ ^ 2 ≤ (κx * ‖d‖ / Real.sqrt μ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hμ.le, le_div_iff₀ hμ]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (div_nonneg (mul_nonneg hM.2.2.2.1.le (norm_nonneg _)) (Real.sqrt_nonneg _)) two_ne_zero).1 h3

/-- Lemma D.6 (form used here): pointwise bound on `‖U‖` when `|ε| ≤ σ̄`. -/
lemma U_norm_le (o : 𝒵 × 𝒳 × ℝ) (hres : |resid M o| ≤ σbar) :
    ‖U M μ lam o‖ ≤
      (3 * κx * κz * ‖M.h0 - hml M μ lam‖ + 2 * κz ^ 2 * ‖Rz M μ (S M (M.h0 - hml M μ lam))‖ +
        σbar * κz) / (2 * Real.sqrt (lam * μ)) +
      κx * κz * ‖Rz M μ (S M (M.h0 - hml M μ lam))‖ / lam := by
  set d := M.h0 - hml M μ lam with hd
  set p := Rz M μ (S M d) with hp
  have hκx := hM.2.2.2.1
  have hκz := hM.2.2.2.2.1
  have hψ := hM.2.2.2.2.2.2.1 o.2.1
  have hϕ := hM.2.2.2.2.2.2.2.1 o.1
  set D := 2 * Real.sqrt (lam * μ) with hD
  have hD0 : 0 < D := by positivity
  have hV := V_norm_le M hM hμ hlam
  rw [U_decomp M hM hμ hlam o]
  -- rewrite the pieces through `V`
  have e1 : ⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d) =
      Vop M μ lam (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d) := by
    rw [map_sub (Vop M μ lam), map_smul (Vop M μ lam)]
  have e2 : TmlInv M μ lam (Sstar M (Rz M μ (S M d))) = Vop M μ lam (S M d) := rfl
  have e3 : Vop M μ lam (Sz M p) - ⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1) =
      Vop M μ lam (Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1) := by
    rw [map_sub (Vop M μ lam), map_smul (Vop M μ lam)]
  have e4 : resid M o • Vop M μ lam (M.ϕ o.1) = Vop M μ lam (resid M o • M.ϕ o.1) := by
    rw [map_smul (Vop M μ lam)]
  rw [e1, e2, e3, e4]
  -- bounds for the four pieces
  have hSd := S_norm_le M hM d
  have n1 : ‖⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d‖ ≤ 2 * κx * κz * ‖d‖ := by
    calc _ ≤ ‖⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1‖ + ‖S M d‖ := norm_sub_le _ _
      _ ≤ κx * ‖d‖ * κz + κx * κz * ‖d‖ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hψ (norm_nonneg _))) hϕ (norm_nonneg _) (by positivity)
      _ = 2 * κx * κz * ‖d‖ := by ring
  have n3 : ‖Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1‖ ≤ 2 * κz ^ 2 * ‖p‖ := by
    calc _ ≤ ‖Sz M p‖ + ‖⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1‖ := norm_sub_le _ _
      _ ≤ κz ^ 2 * ‖p‖ + κz * ‖p‖ * κz := by
          gcongr
          · exact Sz_norm_le M hM p
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right hϕ (norm_nonneg _))) hϕ (norm_nonneg _) (by positivity)
      _ = 2 * κz ^ 2 * ‖p‖ := by ring
  have n4 : ‖resid M o • M.ϕ o.1‖ ≤ σbar * κz := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hres hϕ (norm_nonneg _) hM.2.2.2.2.2.1.le
  have n2 : ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1)‖ ≤ κx * κz * ‖p‖ / lam := by
    rw [norm_smul, Real.norm_eq_abs]
    have a1 : |⟪M.ϕ o.1, p⟫_ℝ| ≤ κz * ‖p‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hϕ (norm_nonneg _))
    have a2 : ‖TmlInv M μ lam (M.ψ o.2.1)‖ ≤ κx / lam :=
      (TmlInv_norm M hM hμ hlam _).trans (div_le_div_of_nonneg_right hψ hlam.le)
    calc _ ≤ κz * ‖p‖ * (κx / lam) := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      _ = κx * κz * ‖p‖ / lam := by ring
  have v1 := (hV (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d)).trans
    (div_le_div_of_nonneg_right n1 hD0.le)
  have v2 := (hV (S M d)).trans (div_le_div_of_nonneg_right hSd hD0.le)
  have v3 := (hV (Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1)).trans (div_le_div_of_nonneg_right n3 hD0.le)
  have v4 := (hV (resid M o • M.ϕ o.1)).trans (div_le_div_of_nonneg_right n4 hD0.le)
  have tri : ‖Vop M μ lam (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d) +
      (⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - Vop M μ lam (S M d)) +
      Vop M μ lam (Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1) + Vop M μ lam (resid M o • M.ϕ o.1)‖ ≤
      ‖Vop M μ lam (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d)‖ +
      ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - Vop M μ lam (S M d)‖ +
      ‖Vop M μ lam (Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1)‖ + ‖Vop M μ lam (resid M o • M.ϕ o.1)‖ :=
    norm_add₄_le
  have t2 : ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - Vop M μ lam (S M d)‖ ≤
      κx * κz * ‖p‖ / lam + κx * κz * ‖d‖ / D := (norm_sub_le _ _).trans (add_le_add n2 v2)
  have : (2 * κx * κz * ‖d‖) / D + (κx * κz * ‖p‖ / lam + κx * κz * ‖d‖ / D) +
      (2 * κz ^ 2 * ‖p‖) / D + (σbar * κz) / D =
      (3 * κx * κz * ‖d‖ + 2 * κz ^ 2 * ‖p‖ + σbar * κz) / D + κx * κz * ‖p‖ / lam := by
    field_simp; ring
  linarith

lemma U_meas : Measurable (U M μ lam) := by
  have hψm := hM.2.1
  have hϕm := hM.2.2.1
  have e : U M μ lam = fun o => _ := funext (U_decomp M hM hμ hlam)
  rw [e]
  have mψd : ∀ v : Hx, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, v⟫_ℝ) := fun v =>
    (hψm.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have mϕp : ∀ v : Hz, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, v⟫_ℝ) := fun v =>
    (hϕm.comp measurable_fst).inner measurable_const
  have mV := Vphi_meas M hM hμ hlam
  have mT : Measurable (fun o : 𝒵 × 𝒳 × ℝ => TmlInv M μ lam (M.ψ o.2.1)) :=
    (TmlInv M μ lam).continuous.measurable.comp (hψm.comp (measurable_fst.comp measurable_snd))
  have mr := resid_meas M hM hμ hlam
  exact ((((mψd _).smul mV).sub measurable_const).add (((mϕp _).smul mT).sub measurable_const)
    |>.add (measurable_const.sub ((mϕp _).smul mV))).add (mr.smul mV)

lemma U_inner_mean (h : Hx) : ∫ o, ⟪U M μ lam o, h⟫_ℝ ∂M.P = 0 := by
  haveI := hM.1
  have hM' := hM
  obtain ⟨_, hψm, hϕm, hκx, hκz, hσ, hψb, hϕb, -, -, hres, hce⟩ := hM'
  set d := M.h0 - hml M μ lam with hd
  set g := TmlInv M μ lam h with hg
  set q := Rz M μ (S M g) with hq
  set p := Rz M μ (S M d) with hp
  have mφ : ∀ v : Hz, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, v⟫_ℝ) := fun v =>
    (hϕm.comp measurable_fst).inner measurable_const
  have mψ : ∀ v : Hx, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, v⟫_ℝ) := fun v =>
    (hψm.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have mres := resid_meas M hM hμ hlam
  have bφ : ∀ (v : Hz), ∀ᵐ o ∂M.P, |⟪M.ϕ o.1, v⟫_ℝ| ≤ κz * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hϕb _) (norm_nonneg _))
  have bψ : ∀ (v : Hx), ∀ᵐ o ∂M.P, |⟪M.ψ o.2.1, v⟫_ℝ| ≤ κx * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hψb _) (norm_nonneg _))
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      Integrable f M.P := fun f hf C hb =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have mulb : ∀ {f1 f2 : 𝒵 × 𝒳 × ℝ → ℝ} {C1 C2 : ℝ}, (∀ᵐ o ∂M.P, |f1 o| ≤ C1) →
      (∀ᵐ o ∂M.P, |f2 o| ≤ C2) → ∀ᵐ o ∂M.P, |f1 o * f2 o| ≤ C1 * C2 := by
    intro f1 f2 C1 C2 h1 h2
    filter_upwards [h1, h2] with o o1 o2
    rw [abs_mul]; exact mul_le_mul o1 o2 (abs_nonneg _) ((abs_nonneg _).trans o1)
  set X1 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX1
  set X2 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ with hX2
  set X3 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX3
  set X4 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => resid M o * ⟪M.ϕ o.1, q⟫_ℝ with hX4
  have i1 : Integrable X1 M.P := intb _ ((mψ d).mul (mφ q)) _ (mulb (bψ d) (bφ q))
  have i2 : Integrable X2 M.P := intb _ ((mψ g).mul (mφ p)) _ (mulb (bψ g) (bφ p))
  have i3 : Integrable X3 M.P := intb _ ((mφ p).mul (mφ q)) _ (mulb (bφ p) (bφ q))
  have i4 : Integrable X4 M.P := intb _ (mres.mul (mφ q)) _ (mulb hres (bφ q))
  have hc1 : ⟪S M d, q⟫_ℝ = ∫ o, X1 o ∂M.P := by
    rw [real_inner_comm, inner_S M hM q d]
    congr 1; funext o; rw [hX1]; simp only; rw [real_inner_comm q (M.ϕ o.1)]; ring
  have hc2 : ⟪p, S M g⟫_ℝ = ∫ o, X2 o ∂M.P := by
    rw [inner_S M hM p g]
    congr 1; funext o; rw [hX2]; simp only; rw [real_inner_comm p (M.ϕ o.1)]; ring
  have hc3 : ⟪Sz M p, q⟫_ℝ = ∫ o, X3 o ∂M.P := by
    rw [Sz_sym M hM, inner_Sz M hM p q]
    congr 1; funext o; rw [hX3]; simp only; rw [real_inner_comm p (M.ϕ o.1)]
  have h4 : ∫ o, X4 o ∂M.P = 0 := by
    have hφm : Measurable fun z : 𝒵 => ⟪M.ϕ z, q⟫_ℝ := hϕm.inner measurable_const
    have hφ : StronglyMeasurable[zSigma] (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, q⟫_ℝ) :=
      (hφm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hri : Integrable (resid M) M.P := intb _ mres _ hres
    have hφf : Integrable ((fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, q⟫_ℝ) * resid M) M.P := by
      have := i4
      refine this.congr (Filter.Eventually.of_forall fun o => ?_)
      simp only [hX4, Pi.mul_apply]; ring
    have e := integral_mul_condExp (P := M.P) hφ hφf hri
    have e2 : ∫ o, X4 o ∂M.P = ∫ o, ⟪M.ϕ o.1, q⟫_ℝ * resid M o ∂M.P := by
      congr 1; funext o; simp only [hX4]; ring
    rw [e2, e]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
      filter_upwards [hce] with o ho
      rw [ho]; simp)]
    simp
  have hpt : ∀ o, ⟪U M μ lam o, h⟫_ℝ =
      (X1 o - ∫ o, X1 o ∂M.P) + (X2 o - ∫ o, X2 o ∂M.P) - (X3 o - ∫ o, X3 o ∂M.P) + X4 o := by
    intro o
    rw [U_inner M hM hμ hlam h o, ← hc1, ← hc2, ← hc3]
    simp only [hX1, hX2, hX3, hX4]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have j1 : Integrable (fun o => X1 o - ∫ o, X1 o ∂M.P) M.P := i1.sub (integrable_const _)
  have j2 : Integrable (fun o => X2 o - ∫ o, X2 o ∂M.P) M.P := i2.sub (integrable_const _)
  have j3 : Integrable (fun o => X3 o - ∫ o, X3 o ∂M.P) M.P := i3.sub (integrable_const _)
  have j12 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) + (X2 o - ∫ o, X2 o ∂M.P)) M.P :=
    j1.add j2
  have j123 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) + (X2 o - ∫ o, X2 o ∂M.P) -
      (X3 o - ∫ o, X3 o ∂M.P)) M.P := j12.sub j3
  rw [integral_add j123 i4, integral_sub j12 j3, integral_add j1 j2, integral_sub i1 (integrable_const _),
    integral_sub i2 (integrable_const _), integral_sub i3 (integrable_const _), h4]
  simp

lemma U_mean : ∫ o, U M μ lam o ∂M.P = 0 := by
  haveI := hM.1
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM μ lam hμ hlam
  have hUi : Integrable (U M μ lam) M.P := Integrable.of_bound hUm aU haU
  have h1 := U_inner_mean M hM hμ hlam (∫ o, U M μ lam o ∂M.P)
  have h2 : ∫ o, ⟪∫ o, U M μ lam o ∂M.P, U M μ lam o⟫_ℝ ∂M.P = 0 := by
    rw [← h1]; congr 1; funext o; exact real_inner_comm _ _
  rw [integral_inner hUi] at h2
  exact inner_self_eq_zero.1 h2

end UNorm


section LWSigma

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

lemma inner_Sx (hM : Standing M κx κz σbar) (a b : Hx) :
    ⟪a, Sx M b⟫_ℝ = ∫ o, ⟪a, M.ψ o.2.1⟫_ℝ * ⟪M.ψ o.2.1, b⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (psi_aesm M hM) (psi_aesm M hM)
    (psi_bdd M hM) (psi_bdd M hM)) a b

variable (hM : Standing M κx κz σbar) {μ : ℝ} (hμ : 0 < μ)
include hM hμ

/-- `⟪Sg, (S_z+μ)^{-1} S g⟫ ≤ ⟪g, S_x g⟫`, i.e. `T_μ ⪯ S_x`. -/
lemma SRS_le_Sx (g : Hx) : ⟪S M g, Rz M μ (S M g)⟫_ℝ ≤ ⟪g, Sx M g⟫_ℝ := by
  haveI := hM.1
  set y := Rz M μ (S M g) with hy
  have hB := Rz_quad_le M hM hμ (S M g)
  rw [← hy] at hB
  have hQ : ⟪y, S M g⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, g⟫_ℝ ∂M.P := inner_S M hM y g
  have hBz : ⟪y, Sz M y⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ϕ o.1, y⟫_ℝ ∂M.P := inner_Sz M hM y y
  have hC : ⟪g, Sx M g⟫_ℝ = ∫ o, ⟪g, M.ψ o.2.1⟫_ℝ * ⟪M.ψ o.2.1, g⟫_ℝ ∂M.P := inner_Sx M hM g g
  have mφ : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ) :=
    measurable_const.inner (hM.2.2.1.comp measurable_fst)
  have mψ : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, g⟫_ℝ) :=
    (hM.2.1.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have ba : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪y, M.ϕ o.1⟫_ℝ| ≤ ‖y‖ * κz := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have bb : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪M.ψ o.2.1, g⟫_ℝ| ≤ κx * ‖g‖ := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ o, |f o| ≤ C) →
      Integrable f M.P := fun f hf C hb =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun o => by rw [Real.norm_eq_abs]; exact hb o)
  have bab : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, g⟫_ℝ| ≤ ‖y‖ * κz * (κx * ‖g‖) := by
    intro o
    rw [abs_mul]
    exact mul_le_mul (ba o) (bb o) (abs_nonneg _) ((abs_nonneg _).trans (ba o))
  have i1 : Integrable (fun o => ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, g⟫_ℝ) M.P :=
    intb _ (mφ.mul mψ) _ bab
  have i2 : Integrable (fun o => ⟪y, M.ϕ o.1⟫_ℝ ^ 2) M.P :=
    intb _ (mφ.pow_const 2) _ (fun o => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ba o) 2)
  have i3 : Integrable (fun o => ⟪M.ψ o.2.1, g⟫_ℝ ^ 2) M.P :=
    intb _ (mψ.pow_const 2) _ (fun o => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bb o) 2)
  have hBz' : ⟪y, Sz M y⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P := by
    rw [hBz]; congr 1; funext o; rw [real_inner_comm (M.ϕ o.1) y, sq]
  have hC' : ⟪g, Sx M g⟫_ℝ = ∫ o, ⟪M.ψ o.2.1, g⟫_ℝ ^ 2 ∂M.P := by
    rw [hC]; congr 1; funext o; rw [real_inner_comm g (M.ψ o.2.1), sq]
  have h2 : 2 * ⟪y, S M g⟫_ℝ ≤ ⟪y, Sz M y⟫_ℝ + ⟪g, Sx M g⟫_ℝ := by
    rw [hQ, hBz', hC', ← integral_const_mul, ← integral_add i2 i3]
    exact integral_mono (i1.const_mul 2) (i2.add i3) (fun o => by
      nlinarith [sq_nonneg (⟪y, M.ϕ o.1⟫_ℝ - ⟪M.ψ o.2.1, g⟫_ℝ)])
  have e : ⟪S M g, y⟫_ℝ = ⟪y, S M g⟫_ℝ := real_inner_comm _ _
  rw [e]; linarith

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

lemma cov_le_Sx (h : Hx) :
    ⟪h, SigmaU M μ lam h⟫_ℝ ≤ 4 * (κx ^ 2 * ‖M.h0 - hml M μ lam‖ ^ 2 +
      2 * κz ^ 2 * ‖Rz M μ (S M (M.h0 - hml M μ lam))‖ ^ 2 + σbar ^ 2) *
      ⟪TmlInv M μ lam h, Sx M (TmlInv M μ lam h)⟫_ℝ := by
  haveI := hM.1
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM μ lam hμ hlam
  have hint := integrable_outer M.P hUm hUm haU haU
  rw [SigmaU, inner_integral_outer M.P hint h h]
  have hM' := hM
  obtain ⟨_, hψm, hϕm, hκx, hκz, hσ, hψb, hϕb, -, -, hres, -⟩ := hM'
  set d := M.h0 - hml M μ lam with hd
  set g := TmlInv M μ lam h with hg
  set q := Rz M μ (S M g) with hq
  set p := Rz M μ (S M d) with hp
  have mφ : ∀ v : Hz, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, v⟫_ℝ) := fun v =>
    (hϕm.comp measurable_fst).inner measurable_const
  have mψ : ∀ v : Hx, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, v⟫_ℝ) := fun v =>
    (hψm.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have mres : Measurable (resid M) := by
    show Measurable fun o : 𝒵 × 𝒳 × ℝ => o.2.2 - ⟪M.h0, M.ψ o.2.1⟫_ℝ
    exact (measurable_snd.comp measurable_snd).sub
      (measurable_const.inner (hψm.comp (measurable_fst.comp measurable_snd)))
  have bφ : ∀ (v : Hz), ∀ᵐ o ∂M.P, |⟪M.ϕ o.1, v⟫_ℝ| ≤ κz * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hϕb _) (norm_nonneg _))
  have bψ : ∀ (v : Hx), ∀ᵐ o ∂M.P, |⟪M.ψ o.2.1, v⟫_ℝ| ≤ κx * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hψb _) (norm_nonneg _))
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      Integrable f M.P := fun f hf C hb =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have memb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      MemLp f 2 M.P := fun f hf C hb =>
    MemLp.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have mulb : ∀ {f1 f2 : 𝒵 × 𝒳 × ℝ → ℝ} {C1 C2 : ℝ}, (∀ᵐ o ∂M.P, |f1 o| ≤ C1) →
      (∀ᵐ o ∂M.P, |f2 o| ≤ C2) → ∀ᵐ o ∂M.P, |f1 o * f2 o| ≤ C1 * C2 := by
    intro f1 f2 C1 C2 h1 h2
    filter_upwards [h1, h2] with o o1 o2
    rw [abs_mul]; exact mul_le_mul o1 o2 (abs_nonneg _) ((abs_nonneg _).trans o1)
  -- the four summands
  set X1 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX1
  set X2 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ with hX2
  set X3 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX3
  set X4 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => resid M o * ⟪M.ϕ o.1, q⟫_ℝ with hX4
  have m1 : Measurable X1 := (mψ d).mul (mφ q)
  have m2 : Measurable X2 := (mψ g).mul (mφ p)
  have m3 : Measurable X3 := (mφ p).mul (mφ q)
  have m4 : Measurable X4 := mres.mul (mφ q)
  have b1 : ∀ᵐ o ∂M.P, |X1 o| ≤ κx * ‖d‖ * (κz * ‖q‖) := mulb (bψ d) (bφ q)
  have b2 : ∀ᵐ o ∂M.P, |X2 o| ≤ κx * ‖g‖ * (κz * ‖p‖) := mulb (bψ g) (bφ p)
  have b3 : ∀ᵐ o ∂M.P, |X3 o| ≤ κz * ‖p‖ * (κz * ‖q‖) := mulb (bφ p) (bφ q)
  have b4 : ∀ᵐ o ∂M.P, |X4 o| ≤ σbar * (κz * ‖q‖) := mulb hres (bφ q)
  have hc1 : ⟪S M d, q⟫_ℝ = ∫ o, X1 o ∂M.P := by
    rw [real_inner_comm, inner_S M hM q d]
    congr 1; funext o; rw [hX1]; simp only; rw [real_inner_comm q (M.ϕ o.1)]; ring
  have hc2 : ⟪p, S M g⟫_ℝ = ∫ o, X2 o ∂M.P := by
    rw [inner_S M hM p g]
    congr 1; funext o; rw [hX2]; simp only; rw [real_inner_comm p (M.ϕ o.1)]; ring
  have hc3 : ⟪Sz M p, q⟫_ℝ = ∫ o, X3 o ∂M.P := by
    rw [Sz_sym M hM, inner_Sz M hM p q]
    congr 1; funext o; rw [hX3]; simp only; rw [real_inner_comm p (M.ϕ o.1)]
  have hQ : ⟪q, Sz M q⟫_ℝ = ∫ o, ⟪M.ϕ o.1, q⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM q q]
    congr 1; funext o; rw [real_inner_comm q (M.ϕ o.1), sq]
  have hP : ⟪p, Sz M p⟫_ℝ = ∫ o, ⟪M.ϕ o.1, p⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM p p]
    congr 1; funext o; rw [real_inner_comm p (M.ϕ o.1), sq]
  -- pointwise bound
  have hpt : ∀ o, ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ ≤
      4 * ((X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
        (X3 o - ∫ o, X3 o ∂M.P) ^ 2 + X4 o ^ 2) := by
    intro o
    rw [real_inner_comm (U M μ lam o) h, U_inner M hM hμ hlam h o, ← hc1, ← hc2, ← hc3]
    simp only [hX1, hX2, hX3, hX4]
    set A := ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ - ⟪S M d, q⟫_ℝ
    set B := ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ - ⟪p, S M g⟫_ℝ
    set Cc := ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ - ⟪Sz M p, q⟫_ℝ
    set D := resid M o * ⟪M.ϕ o.1, q⟫_ℝ
    have : ⟪Sz M p, q⟫_ℝ - ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ = -Cc := by simp only [Cc]; ring
    rw [this]
    nlinarith [sq_nonneg (A - B), sq_nonneg (A + Cc), sq_nonneg (A - D), sq_nonneg (B + Cc),
      sq_nonneg (B - D), sq_nonneg (Cc + D)]
  have hnn : ∀ o, 0 ≤ ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ := fun o => by
    rw [real_inner_comm h]; exact mul_self_nonneg _
  -- integrability of the dominating terms
  have iv : ∀ (X : 𝒵 × 𝒳 × ℝ → ℝ), Measurable X → ∀ C, (∀ᵐ o ∂M.P, |X o| ≤ C) →
      Integrable (fun o => (X o - ∫ o, X o ∂M.P) ^ 2) M.P := by
    intro X hX C hb
    refine intb _ ((hX.sub measurable_const).pow_const 2) ((C + |∫ o, X o ∂M.P|) ^ 2) ?_
    refine sq_bdd M hM hμ hlam ?_
    filter_upwards [hb] with o ho
    exact (abs_sub _ _).trans (by linarith)
  have i1 := iv X1 m1 _ b1
  have i2 := iv X2 m2 _ b2
  have i3 := iv X3 m3 _ b3
  have i4 : Integrable (fun o => X4 o ^ 2) M.P := intb _ (m4.pow_const 2) _ (sq_bdd M hM hμ hlam b4)
  have i12 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2)
      M.P := i1.add i2
  have i123 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
      (X3 o - ∫ o, X3 o ∂M.P) ^ 2) M.P := i12.add i3
  have iS : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
      (X3 o - ∫ o, X3 o ∂M.P) ^ 2 + X4 o ^ 2) M.P := i123.add i4
  have hmain := integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
    (iS.const_mul 4) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3,
    integral_add i1 i2] at hmain
  -- variance bounds
  have v1 := var_le M.P X1 (memb _ m1 _ b1)
  have v2 := var_le M.P X2 (memb _ m2 _ b2)
  have v3 := var_le M.P X3 (memb _ m3 _ b3)
  -- second-moment bounds
  have iq : Integrable (fun o => ⟪M.ϕ o.1, q⟫_ℝ ^ 2) M.P :=
    intb _ ((mφ q).pow_const 2) _ (sq_bdd M hM hμ hlam (bφ q))
  have ip : Integrable (fun o => ⟪M.ϕ o.1, p⟫_ℝ ^ 2) M.P :=
    intb _ ((mφ p).pow_const 2) _ (sq_bdd M hM hμ hlam (bφ p))
  have smb : ∀ {f F : 𝒵 × 𝒳 × ℝ → ℝ} {c : ℝ}, (∀ᵐ o ∂M.P, |f o| ≤ c) →
      ∀ᵐ o ∂M.P, (f o * F o) ^ 2 ≤ c ^ 2 * F o ^ 2 := by
    intro f F c hf
    filter_upwards [hf] with o ho
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ho 2)
      (sq_nonneg _)
  have s1 : ∫ o, X1 o ^ 2 ∂M.P ≤ (κx * ‖d‖) ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m1.pow_const 2) _ (sq_bdd M hM hμ hlam b1))
      (iq.const_mul _) (smb (bψ d))
  have s2 : ∫ o, X2 o ^ 2 ∂M.P ≤ (κx * ‖g‖) ^ 2 * ⟪p, Sz M p⟫_ℝ := by
    rw [hP, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m2.pow_const 2) _ (sq_bdd M hM hμ hlam b2))
      (ip.const_mul _) (smb (bψ g))
  have s3 : ∫ o, X3 o ^ 2 ∂M.P ≤ (κz * ‖p‖) ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m3.pow_const 2) _ (sq_bdd M hM hμ hlam b3))
      (iq.const_mul _) (smb (bφ p))
  have s4 : ∫ o, X4 o ^ 2 ∂M.P ≤ σbar ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae i4 (iq.const_mul _) (smb hres)
  -- operator bounds, now against `⟪g, S_x g⟫`
  have hGx : ⟪g, Sx M g⟫_ℝ = ∫ o, ⟪M.ψ o.2.1, g⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sx M hM g g]; congr 1; funext o; rw [real_inner_comm g (M.ψ o.2.1), sq]
  have hQq : ⟪q, Sz M q⟫_ℝ ≤ ⟪g, Sx M g⟫_ℝ := by
    have h1 := Rz_quad_le M hM hμ (S M g)
    have h2 := SRS_le_Sx M hM hμ g
    have e : ⟪S M g, Rz M μ (S M g)⟫_ℝ = ⟪Rz M μ (S M g), S M g⟫_ℝ := real_inner_comm _ _
    linarith
  have ig : Integrable (fun o => ⟪M.ψ o.2.1, g⟫_ℝ ^ 2) M.P :=
    intb _ ((mψ g).pow_const 2) _ (sq_bdd M hM hμ hlam (bψ g))
  have s2' : ∫ o, X2 o ^ 2 ∂M.P ≤ (κz * ‖p‖) ^ 2 * ⟪g, Sx M g⟫_ℝ := by
    rw [hGx, ← integral_const_mul]
    refine integral_mono_ae (intb _ (m2.pow_const 2) _ (sq_bdd M hM hμ hlam b2))
      (ig.const_mul _) ?_
    filter_upwards [smb (F := fun o => ⟪M.ψ o.2.1, g⟫_ℝ) (bφ p)] with o ho
    simp only [hX2] at ho ⊢
    rw [mul_comm (⟪M.ψ o.2.1, g⟫_ℝ)]; exact ho
  have hG0 : 0 ≤ ⟪g, Sx M g⟫_ℝ := by rw [hGx]; exact integral_nonneg fun o => sq_nonneg _
  have hk1 : (κx * ‖d‖) ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ (κx * ‖d‖) ^ 2 * ⟪g, Sx M g⟫_ℝ :=
    mul_le_mul_of_nonneg_left hQq (sq_nonneg _)
  have hk3 : (κz * ‖p‖) ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ (κz * ‖p‖) ^ 2 * ⟪g, Sx M g⟫_ℝ :=
    mul_le_mul_of_nonneg_left hQq (sq_nonneg _)
  have hk4 : σbar ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ σbar ^ 2 * ⟪g, Sx M g⟫_ℝ :=
    mul_le_mul_of_nonneg_left hQq (sq_nonneg _)
  calc ∫ o, ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ ∂M.P
      ≤ 4 * (∫ o, (X1 o - ∫ o, X1 o ∂M.P) ^ 2 ∂M.P + ∫ o, (X2 o - ∫ o, X2 o ∂M.P) ^ 2 ∂M.P +
        ∫ o, (X3 o - ∫ o, X3 o ∂M.P) ^ 2 ∂M.P + ∫ o, X4 o ^ 2 ∂M.P) := hmain
    _ ≤ 4 * ((κx * ‖d‖) ^ 2 * ⟪g, Sx M g⟫_ℝ + (κz * ‖p‖) ^ 2 * ⟪g, Sx M g⟫_ℝ +
        (κz * ‖p‖) ^ 2 * ⟪g, Sx M g⟫_ℝ + σbar ^ 2 * ⟪g, Sx M g⟫_ℝ) := by
        gcongr
        · exact v1.trans (s1.trans hk1)
        · exact v2.trans s2'
        · exact v3.trans (s3.trans hk3)
        · exact s4.trans hk4
    _ = _ := by ring

lemma Sigma_pos (h : Hx) : 0 ≤ ⟪h, SigmaU M μ lam h⟫_ℝ := by
  haveI := hM.1
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM μ lam hμ hlam
  have hint := integrable_outer M.P hUm hUm haU haU
  rw [SigmaU, inner_integral_outer M.P hint h h]
  exact integral_nonneg fun o => by rw [real_inner_comm h]; exact mul_self_nonneg _

end LWSigma

section CF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma eig_nonneg (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (s : ℕ) : 0 ≤ eigenvalue A s :=
  Real.iInf_nonneg fun _ => Real.iSup_nonneg fun x => hA x

lemma bdd_quad (B : E →L[ℝ] E) (V : Submodule ℝ E) :
    BddAbove (Set.range fun x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} => ⟪(x : E), B x⟫_ℝ) := by
  refine ⟨‖B‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc ⟪(x : E), B x⟫_ℝ ≤ ‖(x : E)‖ * ‖B x‖ := real_inner_le_norm _ _
    _ ≤ ‖(x : E)‖ * (‖B‖ * ‖(x : E)‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ := by rw [x.2.2]; ring

/-- Weyl monotonicity for the min–max eigenvalues. -/
lemma eig_mono (A B : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    (hAB : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, B x⟫_ℝ) (s : ℕ) : eigenvalue A s ≤ eigenvalue B s := by
  unfold eigenvalue
  refine ciInf_mono ⟨0, ?_⟩ fun V => ciSup_mono (bdd_quad B V.1) fun x => hAB x
  rintro _ ⟨V, rfl⟩
  exact Real.iSup_nonneg fun x => hA x

lemma eig_bdd_below (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (s : ℕ) :
    BddBelow (Set.range fun V : {V : Submodule ℝ E // FiniteDimensional ℝ V ∧
      Module.finrank ℝ V + 1 ≤ s} => ⨆ x : {x : E // x ∈ V.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨V, rfl⟩
  exact Real.iSup_nonneg fun x => hA x

/-- `ν_s(T B T) ≤ L² ν_s(B)` for symmetric `T` with `‖T x‖ ≤ L ‖x‖`. -/
lemma eig_conj_le (T B : E →L[ℝ] E) (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hTL : ∀ x, ‖T x‖ ≤ L * ‖x‖) (hB : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) (s : ℕ) (hs : 1 ≤ s) :
    eigenvalue (T ∘L B ∘L T) s ≤ L ^ 2 * eigenvalue B s := by
  have hTBT : ∀ x, ⟪x, (T ∘L B ∘L T) x⟫_ℝ = ⟪T x, B (T x)⟫_ℝ := fun x => by
    simp only [ContinuousLinearMap.comp_apply]; rw [← hT]
  have hpos : ∀ x, 0 ≤ ⟪x, (T ∘L B ∘L T) x⟫_ℝ := fun x => by rw [hTBT]; exact hB _
  haveI : Nonempty {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ s} :=
    ⟨⟨⊥, inferInstance, by simp; omega⟩⟩
  unfold eigenvalue
  rw [Real.mul_iInf_of_nonneg (sq_nonneg L)]
  refine le_ciInf fun V' => ?_
  haveI := V'.2.1
  let V : Submodule ℝ E := V'.1.map (T : E →ₗ[ℝ] E)
  have hVf : FiniteDimensional ℝ V := inferInstance
  have hVr : Module.finrank ℝ V + 1 ≤ s :=
    (Nat.add_le_add_right (Submodule.finrank_map_le _ _) 1).trans V'.2.2
  refine (ciInf_le (eig_bdd_below _ hpos s) ⟨V, hVf, hVr⟩).trans ?_
  have hsup0 : 0 ≤ ⨆ x : {x : E // x ∈ V'.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), B x⟫_ℝ :=
    Real.iSup_nonneg fun x => hB x
  rcases isEmpty_or_nonempty {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} with he | hne
  · rw [Real.iSup_of_isEmpty]; positivity
  refine ciSup_le fun x => ?_
  rw [hTBT]
  have hTx : T x ∈ V'.1ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have := (Submodule.mem_orthogonal V (x : E)).1 x.2.1 (T v) (Submodule.mem_map_of_mem hv)
    rw [← hT]; exact this
  have hnorm : ‖T x‖ ≤ L := by have := hTL x; rwa [x.2.2, mul_one] at this
  by_cases h0 : T x = 0
  · rw [h0]; simp; positivity
  set c := ‖T x‖ with hc
  have hcpos : 0 < c := norm_pos_iff.2 h0
  set u : E := c⁻¹ • T x with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcpos.ne']
  have huV : u ∈ V'.1ᗮ := Submodule.smul_mem _ _ hTx
  have hTxu : T x = c • u := by rw [hu, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  have hle : ⟪u, B u⟫_ℝ ≤ ⨆ x : {x : E // x ∈ V'.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), B x⟫_ℝ :=
    le_ciSup (f := fun x : {x : E // x ∈ V'.1ᗮ ∧ ‖x‖ = 1} => ⟪(x : E), B x⟫_ℝ)
      (bdd_quad B V'.1) ⟨u, huV, hu1⟩
  rw [hTxu, map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have hc2 : c * c ≤ L ^ 2 := by nlinarith
  calc c * (c * ⟪u, B u⟫_ℝ) = (c * c) * ⟪u, B u⟫_ℝ := by ring
    _ ≤ L ^ 2 * ⨆ x : {x : E // x ∈ V'.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), B x⟫_ℝ :=
      mul_le_mul hc2 hle (hB u) (sq_nonneg L)

lemma lwSq_le (A B : E →L[ℝ] E) {k : ℝ} (hk : 0 ≤ k) (m : ℕ)
    (hA : ∀ s, 1 ≤ s → 0 ≤ eigenvalue A s) (hAB : ∀ s, 1 ≤ s → eigenvalue A s ≤ k * eigenvalue B s)
    (hBs : Summable fun s : ℕ => if m < s then eigenvalue B s else 0) :
    localWidthSq A m ≤ k * localWidthSq B m := by
  unfold localWidthSq
  rw [← tsum_mul_left]
  have hle : ∀ s : ℕ, (if m < s then eigenvalue A s else 0) ≤
      k * (if m < s then eigenvalue B s else 0) := by
    intro s; split_ifs with h
    · exact hAB s (by omega)
    · simp
  have hA0 : ∀ s : ℕ, 0 ≤ (if m < s then eigenvalue A s else 0) := by
    intro s; split_ifs with h
    · exact hA s (by omega)
    · exact le_rfl
  apply Real.tsum_le_of_sum_range_le hA0
  intro N
  exact (Finset.sum_le_sum fun s _ => hle s).trans
    ((hBs.mul_left k).sum_le_tsum _ (fun s _ => (hA0 s).trans (hle s)))

end CF

section NZ

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar) {μ : ℝ} (hμ : 0 < μ)
include hM hμ

lemma A_quad (x : Hz) : ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ =
    ⟪Rz M μ x, Sz M (Rz M μ x)⟫_ℝ := by
  simp only [ContinuousLinearMap.comp_apply]
  rw [← Rz_sym M hM hμ x, Rz_Sz M hM hμ, ← Sz_Rz M hM hμ]

lemma A_pos (x : Hz) : 0 ≤ ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ := by
  rw [A_quad M hM hμ, real_inner_comm]; exact Sz_pos M hM _

lemma nz_nonneg : 0 ≤ nz M μ := by
  unfold nz posTrace localWidthSq
  refine tsum_nonneg fun s => ?_
  split_ifs
  · exact eig_nonneg _ (A_pos M hM hμ) s
  · exact le_rfl

/-- The effective dimension `n_z(µ)` is either `0` (non-summable eigenvalues, Lean convention) or
bounded below by a constant determined by the top eigenvalue of `S_z`. -/
lemma nz_lower {c : ℝ} (hc : 0 < c) (h1 : c ≤ eigenvalue (Sz M) 1) (hμ1 : μ ≤ 1) :
    nz M μ = 0 ∨ c / (2 * (κz ^ 2 + 1) ^ 2) ≤ nz M μ := by
  set A := Rz M μ ∘L Rz M μ ∘L Sz M with hA
  have hSzpos : ∀ x, 0 ≤ ⟪x, Sz M x⟫_ℝ := fun x => by
    rw [real_inner_comm]; exact Sz_pos M hM x
  have hbot : FiniteDimensional ℝ (⊥ : Submodule ℝ Hz) ∧
      Module.finrank ℝ (⊥ : Submodule ℝ Hz) + 1 ≤ 1 := ⟨inferInstance, by simp⟩
  have hle1 : eigenvalue (Sz M) 1 ≤ ⨆ x : {x : Hz // x ∈ (⊥ : Submodule ℝ Hz)ᗮ ∧ ‖x‖ = 1},
      ⟪(x : Hz), Sz M x⟫_ℝ :=
    ciInf_le (eig_bdd_below _ hSzpos 1) ⟨⊥, hbot⟩
  have hlt : c / 2 < ⨆ x : {x : Hz // x ∈ (⊥ : Submodule ℝ Hz)ᗮ ∧ ‖x‖ = 1},
      ⟪(x : Hz), Sz M x⟫_ℝ := by linarith
  rcases isEmpty_or_nonempty {x : Hz // x ∈ (⊥ : Submodule ℝ Hz)ᗮ ∧ ‖x‖ = 1} with he | hne
  · rw [Real.iSup_of_isEmpty] at hlt; linarith
  obtain ⟨w, hv⟩ := exists_lt_of_lt_ciSup hlt
  set v : Hz := (w : Hz) with hvw
  have hv1 : ‖v‖ = 1 := w.2.2
  set x := Sz M v + μ • v with hx
  have hRx : Rz M μ x = v := by
    unfold Rz
    refine inverse_apply_of_eq (Rz_unit M hM hμ) ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, hx]
  have hAx : ⟪x, A x⟫_ℝ = ⟪v, Sz M v⟫_ℝ := by rw [hA, A_quad M hM hμ, hRx]
  have hxn : ‖x‖ ≤ κz ^ 2 + 1 := by
    calc ‖x‖ ≤ ‖Sz M v‖ + ‖μ • v‖ := norm_add_le _ _
      _ ≤ κz ^ 2 * ‖v‖ + μ * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
          linarith [Sz_norm_le M hM v]
      _ ≤ κz ^ 2 + 1 := by rw [hv1]; linarith
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hAx; linarith
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set y := ‖x‖⁻¹ • x with hy
  have hy1 : ‖y‖ = 1 := by
    rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  have hAy : ⟪y, A y⟫_ℝ = ‖x‖⁻¹ ^ 2 * ⟪v, Sz M v⟫_ℝ := by
    rw [hy, map_smul, inner_smul_left, inner_smul_right, hAx]; simp only [conj_trivial]; ring
  have hyv : c / (2 * (κz ^ 2 + 1) ^ 2) ≤ ⟪y, A y⟫_ℝ := by
    rw [hAy]
    have hk : 0 < κz ^ 2 + 1 := by positivity
    have h2 : 1 / (κz ^ 2 + 1) ^ 2 ≤ ‖x‖⁻¹ ^ 2 := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hxpos.le hxn 2)
    calc c / (2 * (κz ^ 2 + 1) ^ 2) = 1 / (κz ^ 2 + 1) ^ 2 * (c / 2) := by field_simp
      _ ≤ ‖x‖⁻¹ ^ 2 * ⟪v, Sz M v⟫_ℝ :=
        mul_le_mul h2 hv.le (by positivity) (by positivity)
  -- `ν₁(A) ≥ ⟪y, A y⟫`
  have hnu1 : ⟪y, A y⟫_ℝ ≤ eigenvalue A 1 := by
    unfold eigenvalue
    haveI : Nonempty {V : Submodule ℝ Hz // FiniteDimensional ℝ V ∧
        Module.finrank ℝ V + 1 ≤ 1} := ⟨⟨⊥, hbot⟩⟩
    refine le_ciInf fun V => ?_
    haveI := V.2.1
    have hV0 : Module.finrank ℝ V.1 = 0 := by have := V.2.2; omega
    have hVb : V.1 = ⊥ := Submodule.finrank_eq_zero.1 hV0
    have hyV : y ∈ V.1ᗮ := by rw [hVb, Submodule.bot_orthogonal_eq_top]; trivial
    exact le_ciSup (f := fun x : {x : Hz // x ∈ V.1ᗮ ∧ ‖x‖ = 1} => ⟪(x : Hz), A x⟫_ℝ)
      (bdd_quad A V.1) ⟨y, hyV, hy1⟩
  unfold nz posTrace localWidthSq
  by_cases hs : Summable fun s : ℕ => if 0 < s then eigenvalue A s else 0
  · right
    have := hs.le_tsum 1 (fun j _ => by
      split_ifs
      · exact eig_nonneg _ (A_pos M hM hμ) j
      · exact le_rfl)
    simp only [Nat.lt_irrefl, if_true, zero_lt_one] at this
    exact hyv.trans (hnu1.trans this)
  · left; exact tsum_eq_zero_of_not_summable hs


/-- Quadratic-form comparison for `B = (S_z+µ)^{-2} S_z` (all through `z = (S_z+µ)^{-1} x`). -/
lemma B_bounds (x : Hz) :
    μ ^ 2 * ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ ≤ ⟪x, Sz M x⟫_ℝ ∧
    4 * μ * ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ ≤ ‖x‖ ^ 2 ∧
    ⟪x, Sz M x⟫_ℝ ≤ (κz ^ 2 + μ) ^ 2 * ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ := by
  rw [A_quad M hM hμ]
  set z := Rz M μ x with hz
  have hx : x = Sz M z + μ • z := by rw [hz, Sz_Rz M hM hμ]; abel
  set a := ⟪z, Sz M z⟫_ℝ with ha
  set b := ⟪Sz M z, Sz M z⟫_ℝ with hb
  set c3 := ⟪Sz M z, Sz M (Sz M z)⟫_ℝ with hc3
  set w := ⟪z, z⟫_ℝ with hw
  have ha0 : 0 ≤ a := by rw [ha, real_inner_comm]; exact Sz_pos M hM z
  have hb0 : 0 ≤ b := real_inner_self_nonneg
  have hc0 : 0 ≤ c3 := by rw [hc3, real_inner_comm]; exact Sz_pos M hM _
  have hw0 : 0 ≤ w := real_inner_self_nonneg
  have hsym : ⟪z, Sz M (Sz M z)⟫_ℝ = b := by rw [← Sz_sym M hM]
  have hza : ⟪Sz M z, z⟫_ℝ = a := real_inner_comm _ _
  have hxSx : ⟪x, Sz M x⟫_ℝ = c3 + 2 * μ * b + μ ^ 2 * a := by
    rw [hx]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [hsym]
    simp only [← hb, ← ha, ← hc3, hza]
    ring
  have hxx : ‖x‖ ^ 2 = b + 2 * μ * a + μ ^ 2 * w := by
    rw [← real_inner_self_eq_norm_sq, hx]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    simp only [← hb, ← ha, ← hw, hza]
    ring
  -- Cauchy–Schwarz `a² ≤ w b`
  have hcs : a ^ 2 ≤ w * b := by
    have h := abs_real_inner_le_norm z (Sz M z)
    have h2 : a ^ 2 ≤ (‖z‖ * ‖Sz M z‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h2
    exact h2
  -- `c3 ≤ κz² b` and `b ≤ κz² a`
  have hκz0 : 0 ≤ κz := hM.2.2.2.2.1.le
  have hSn : ∀ y : Hz, ‖Sz M y‖ ≤ κz ^ 2 * ‖y‖ := Sz_norm_le M hM
  have hc3b : c3 ≤ κz ^ 2 * b := by
    have h1 := real_inner_le_norm (Sz M z) (Sz M (Sz M z))
    have h2 := hSn (Sz M z)
    have hbn : b = ‖Sz M z‖ ^ 2 := real_inner_self_eq_norm_sq _
    calc c3 ≤ ‖Sz M z‖ * ‖Sz M (Sz M z)‖ := h1
      _ ≤ ‖Sz M z‖ * (κz ^ 2 * ‖Sz M z‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = κz ^ 2 * b := by rw [hbn]; ring
  have hba : b ≤ κz ^ 2 * a := by
    have h := cs_pos (Sz M) (Sz_pos M hM) (Sz_sym M hM) z (Sz M z)
    -- h : b ^ 2 ≤ ⟪Sz z, z⟫ * ⟪Sz (Sz z), Sz z⟫
    rw [← real_inner_comm (Sz M (Sz M z)) (Sz M z)] at h
    simp only [← hb, ← hc3, hza] at h
    have h' : b ^ 2 ≤ a * (κz ^ 2 * b) := h.trans (mul_le_mul_of_nonneg_left hc3b ha0)
    rcases hb0.lt_or_eq with hbp | hbz
    · nlinarith
    · rw [← hbz]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hxSx]; nlinarith
  · rw [hxx]
    have h1 : (2 * μ * a) ^ 2 ≤ (b + μ ^ 2 * w) ^ 2 := by
      have : (2 * μ * a) ^ 2 = 4 * μ ^ 2 * a ^ 2 := by ring
      rw [this]
      have h4 : 4 * μ ^ 2 * a ^ 2 ≤ 4 * μ ^ 2 * (w * b) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      nlinarith [sq_nonneg (b - μ ^ 2 * w)]
    have h2 : 2 * μ * a ≤ b + μ ^ 2 * w :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    linarith
  · rw [hxSx]
    have : c3 + 2 * μ * b ≤ κz ^ 2 * (κz ^ 2 * a) + 2 * μ * (κz ^ 2 * a) := by
      have := mul_le_mul_of_nonneg_left hba (by positivity : (0:ℝ) ≤ 2 * μ)
      have h2 := mul_le_mul_of_nonneg_left hba (sq_nonneg κz)
      linarith
    nlinarith

end NZ

end UniformKIV.D1

namespace UniformKIV.GCB

theorem le_of_log_le' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Real.log x ≤ Real.log y) :
    x ≤ y := (Real.log_le_log_iff hx hy).1 h

theorem log_le_rpow_ev (c k δ : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (c * (n : ℝ) ^ k) ≤ (n : ℝ) ^ δ := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (|Real.log c| + 2 * k / δ + 1), eventually_ge_atTop 1]
    with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set t := (n : ℝ) ^ (δ / 2) with ht_def
  have hlog : Real.log (c * (n : ℝ) ^ k) = Real.log c + k * Real.log n := by
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn0 k).ne', Real.log_rpow hn0]
  have hl : Real.log n ≤ t / (δ / 2) := Real.log_le_rpow_div hn0.le (by positivity)
  have htt : (n : ℝ) ^ δ = t * t := by
    rw [ht_def, ← Real.rpow_add hn0]; ring_nf
  have hA : 0 ≤ 2 * k / δ := by positivity
  have hkl : k * Real.log n ≤ 2 * k / δ * t := by
    have := mul_le_mul_of_nonneg_left hl hk
    calc k * Real.log n ≤ k * (t / (δ / 2)) := this
      _ = 2 * k / δ * t := by field_simp
  rw [hlog, htt]
  have hlc := le_abs_self (Real.log c)
  have ht1 : 1 ≤ t := by linarith [abs_nonneg (Real.log c)]
  nlinarith [abs_nonneg (Real.log c)]



section Rates
variable {m l N L ρx ρz α ε K Cz Kb : ℝ}
  (hm0 : 0 < m) (hml : m ≤ l) (hl1 : l < 1) (hN : 1 ≤ N) (hL : 1 ≤ L)
  (hρx1 : 1 < ρx) (hρx2 : ρx ≤ 2) (hρz1 : 1 < ρz) (hρz2 : ρz ≤ 2) (hα0 : 0 ≤ α)
  (hK : 0 < K) (hCz : 0 < Cz) (hKb : 0 < Kb) (hε : 0 < ε)
  (R4 : m ^ (-4 : ℝ) * l ^ (2 * α - 2 + ρx) ≤ K * N ^ (1 - ε))
  (R5 : m ^ (-(1 + 2 * ρz)) * l ^ (2 * α - 1 + ρx) ≤ K * N ^ (1 - ε))
  (R6 : m ^ (-(1 + ρz)) * l ^ (-3 / 2 + ρx / 2) ≤ K * N ^ (1 - ε))
  (R7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * N ^ (1 - ε))
include hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε

omit hL hρx1 hρx2 hρz1 hρz2 hα0 hCz hKb in
lemma basics : 0 < l ∧ 0 < N ∧ Real.log m ≤ Real.log l ∧ Real.log l < 0 ∧ 0 ≤ Real.log N := by
  have hl0 : 0 < l := lt_of_lt_of_le hm0 hml
  exact ⟨hl0, by linarith, Real.log_le_log hm0 hml, Real.log_neg hl0 hl1, Real.log_nonneg hN⟩

include R6 in
lemma t1 : Real.sqrt N * l ^ (ρx / 2) * ((Cz * m ^ (-ρz)) ^ ((3 : ℝ) / 2) * L ^ 4 /
    (N ^ 2 * l ^ 2 * m)) ≤ Cz ^ ((3 : ℝ) / 2) * K ^ ((3 : ℝ) / 2) * L ^ 4 * N ^ (-ε / 2) := by
  obtain ⟨hl0, hN0, hab, hb, hc⟩ := basics hm0 hml hl1 hN hK hε
  have hd := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have r6 := Real.log_le_log (by positivity) R6
  apply le_of_log_le' (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt] at r6 ⊢
  have h1 : (3 - ρx) * Real.log l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hb.le
  push_cast
  nlinarith


include R6 in
lemma t2 : Real.sqrt N * l ^ (ρx / 2) * ((Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2))) ≤ Cz ^ ((1 : ℝ) / 2) * K * L ^ 4 * N ^ (-ε / 2) := by
  obtain ⟨hl0, hN0, hab, hb, hc⟩ := basics hm0 hml hl1 hN hK hε
  have hd := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have r := Real.log_le_log (by positivity) R6
  apply le_of_log_le' (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt] at r ⊢
  have h1 : (ρz - 1) * Real.log m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  push_cast
  nlinarith

include R6 in
lemma t3 : Real.sqrt N * l ^ (ρx / 2) * ((Cz * m ^ (-ρz)) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m)) ≤ Cz * K * L ^ 4 * N ^ (-ε / 2) := by
  obtain ⟨hl0, hN0, hab, hb, hc⟩ := basics hm0 hml hl1 hN hK hε
  have hd := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have r := Real.log_le_log (by positivity) R6
  apply le_of_log_le' (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt] at r ⊢
  push_cast
  nlinarith

include R7 in
lemma t4 : Real.sqrt N * l ^ (ρx / 2) * (L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2))) ≤ K ^ ((1 : ℝ) / 2) * L ^ 4 * N ^ (-ε / 2) := by
  obtain ⟨hl0, hN0, hab, hb, hc⟩ := basics hm0 hml hl1 hN hK hε
  have hd := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have r := Real.log_le_log (by positivity) R7
  apply le_of_log_le' (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt] at r ⊢
  push_cast
  nlinarith

include R6 in
lemma t5 : Real.sqrt N * l ^ (ρx / 2) * ((Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m))) ≤ Cz ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) * L ^ 4 * N ^ (-ε / 2) := by
  obtain ⟨hl0, hN0, hab, hb, hc⟩ := basics hm0 hml hl1 hN hK hε
  have hd := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have r := Real.log_le_log (by positivity) R6
  apply le_of_log_le' (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt] at r ⊢
  have h1 : (ρx + 1) * Real.log l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hb.le
  push_cast
  nlinarith

include R4 in
lemma b1 : Real.sqrt N * l ^ (ρx / 2) * (L ^ 2 / (N * l * m ^ 2) * (Kb * l ^ α)) ≤ K ^ ((1 : ℝ) / 2) * Kb * L ^ 4 * N ^ (-ε / 2) := by
  obtain ⟨hl0, hN0, hab, hb, hc⟩ := basics hm0 hml hl1 hN hK hε
  have hd := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have r := Real.log_le_log (by positivity) R4
  apply le_of_log_le' (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt] at r ⊢
  push_cast
  nlinarith

include R5 in
lemma b2 : Real.sqrt N * l ^ (ρx / 2) * (L ^ 2 * (Cz * m ^ (-ρz)) / (N * Real.sqrt (l * m)) * (Kb * l ^ α)) ≤ Cz * K ^ ((1 : ℝ) / 2) * Kb * L ^ 4 * N ^ (-ε / 2) := by
  obtain ⟨hl0, hN0, hab, hb, hc⟩ := basics hm0 hml hl1 hN hK hε
  have hd := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have r := Real.log_le_log (by positivity) R5
  apply le_of_log_le' (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt] at r ⊢
  push_cast
  nlinarith

include R4 in
lemma b3 : Real.sqrt N * l ^ (ρx / 2) * (L ^ 2 * (Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) / (N * l * m) * (Kb * l ^ α)) ≤ Cz ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) * Kb * L ^ 4 * N ^ (-ε / 2) := by
  obtain ⟨hl0, hN0, hab, hb, hc⟩ := basics hm0 hml hl1 hN hK hε
  have hd := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  have r := Real.log_le_log (by positivity) R4
  apply le_of_log_le' (by positivity) (by positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_sqrt] at r ⊢
  have h1 : (2 - ρz) * Real.log m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  push_cast
  nlinarith


include R4 R5 R6 R7 in
lemma total : Real.sqrt N * l ^ (ρx / 2) * (((Cz * m ^ (-ρz)) ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m)) + ((Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2))) + ((Cz * m ^ (-ρz)) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m)) + (L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2))) + ((Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m))) +
    ((L ^ 2 / (N * l * m ^ 2)) + (L ^ 2 * (Cz * m ^ (-ρz)) / (N * Real.sqrt (l * m))) + (L ^ 2 * (Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) / (N * l * m))) * (Kb * l ^ α)) ≤
    (Cz ^ ((3 : ℝ) / 2) * K ^ ((3 : ℝ) / 2) + Cz ^ ((1 : ℝ) / 2) * K + Cz * K + K ^ ((1 : ℝ) / 2) + Cz ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) + K ^ ((1 : ℝ) / 2) * Kb + Cz * K ^ ((1 : ℝ) / 2) * Kb + Cz ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) * Kb) * L ^ 4 * N ^ (-ε / 2) := by
  have h1 := t1 hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε R6
  have h2 := t2 hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε R6
  have h3 := t3 hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε R6
  have h4 := t4 hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε R7
  have h5 := t5 hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε R6
  have h6 := b1 hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε R4
  have h7 := b2 hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε R5
  have h8 := b3 hm0 hml hl1 hN hL hρx1 hρx2 hρz1 hρz2 hα0 hK hCz hKb hε R4
  have e : Real.sqrt N * l ^ (ρx / 2) * (((Cz * m ^ (-ρz)) ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m)) + ((Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2))) + ((Cz * m ^ (-ρz)) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m)) + (L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2))) + ((Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m))) +
    ((L ^ 2 / (N * l * m ^ 2)) + (L ^ 2 * (Cz * m ^ (-ρz)) / (N * Real.sqrt (l * m))) + (L ^ 2 * (Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) / (N * l * m))) * (Kb * l ^ α)) =
    Real.sqrt N * l ^ (ρx / 2) * ((Cz * m ^ (-ρz)) ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m)) + Real.sqrt N * l ^ (ρx / 2) * ((Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2))) +
    Real.sqrt N * l ^ (ρx / 2) * ((Cz * m ^ (-ρz)) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m)) + Real.sqrt N * l ^ (ρx / 2) * (L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2))) +
    Real.sqrt N * l ^ (ρx / 2) * ((Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m))) + Real.sqrt N * l ^ (ρx / 2) * (L ^ 2 / (N * l * m ^ 2) * (Kb * l ^ α)) +
    Real.sqrt N * l ^ (ρx / 2) * (L ^ 2 * (Cz * m ^ (-ρz)) / (N * Real.sqrt (l * m)) * (Kb * l ^ α)) +
    Real.sqrt N * l ^ (ρx / 2) * (L ^ 2 * (Cz * m ^ (-ρz)) ^ ((1 : ℝ) / 2) / (N * l * m) * (Kb * l ^ α)) := by ring
  rw [e]
  nlinarith [h1, h2, h3, h4, h5, h6, h7, h8]

end Rates

lemma vrate_le {x Z L N l m : ℝ} (hx : 0 ≤ x) (hxZ : x ≤ Z) (hL : 0 ≤ L) (hN : 0 < N) (hl : 0 < l)
    (hm : 0 < m) :
    max (max (max (x ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m)) (x ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2)))) (max (x * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m)) (L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2))))) (x ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m))) ≤
      (Z ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m)) + (Z ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2))) + (Z * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m)) + (L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2))) + (Z ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m))) := by
  have hZ : 0 ≤ Z := hx.trans hxZ
  have a1 : x ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m) ≤ Z ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m) := by gcongr
  have a2 : x ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2)) ≤ Z ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2)) := by gcongr
  have a3 : x * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m) ≤ Z * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m) := by gcongr
  have a5 : x ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m)) ≤ Z ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m)) := by gcongr
  have p1 : 0 ≤ Z ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m) := by positivity
  have p2 : 0 ≤ Z ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2)) := by positivity
  have p3 : 0 ≤ Z * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m) := by positivity
  have p4 : 0 ≤ L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2)) := by positivity
  have p5 : 0 ≤ Z ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m)) := by positivity
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_ <;> linarith

lemma brate_le {x Z L N l m b Kb α : ℝ} (hx : 0 ≤ x) (hxZ : x ≤ Z) (hL : 0 ≤ L) (hN : 0 < N)
    (hl : 0 < l) (hm : 0 < m) (hb : 0 ≤ b) (hbK : b ≤ Kb * l ^ α) :
    max (max (L ^ 2 / (N * l * m ^ 2)) (L ^ 2 * x / (N * Real.sqrt (l * m)))) (L ^ 2 * x ^ ((1 : ℝ) / 2) / (N * l * m)) * b ≤
      ((L ^ 2 / (N * l * m ^ 2)) + (L ^ 2 * Z / (N * Real.sqrt (l * m))) + (L ^ 2 * Z ^ ((1 : ℝ) / 2) / (N * l * m))) * (Kb * l ^ α) := by
  have hZ : 0 ≤ Z := hx.trans hxZ
  have a2 : L ^ 2 * x / (N * Real.sqrt (l * m)) ≤ L ^ 2 * Z / (N * Real.sqrt (l * m)) := by gcongr
  have a3 : L ^ 2 * x ^ ((1 : ℝ) / 2) / (N * l * m) ≤ L ^ 2 * Z ^ ((1 : ℝ) / 2) / (N * l * m) := by gcongr
  have p1 : 0 ≤ L ^ 2 / (N * l * m ^ 2) := by positivity
  have p2 : 0 ≤ L ^ 2 * Z / (N * Real.sqrt (l * m)) := by positivity
  have p3 : 0 ≤ L ^ 2 * Z ^ ((1 : ℝ) / 2) / (N * l * m) := by positivity
  have hmx : max (max (L ^ 2 / (N * l * m ^ 2)) (L ^ 2 * x / (N * Real.sqrt (l * m)))) (L ^ 2 * x ^ ((1 : ℝ) / 2) / (N * l * m)) ≤ (L ^ 2 / (N * l * m ^ 2)) + (L ^ 2 * Z / (N * Real.sqrt (l * m))) + (L ^ 2 * Z ^ ((1 : ℝ) / 2) / (N * l * m)) := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have hmx0 : 0 ≤ max (max (L ^ 2 / (N * l * m ^ 2)) (L ^ 2 * x / (N * Real.sqrt (l * m)))) (L ^ 2 * x ^ ((1 : ℝ) / 2) / (N * l * m)) :=
    le_max_of_le_left (le_max_of_le_left (by positivity))
  exact mul_le_mul hmx hbK hb (by positivity)


lemma vrate_le' {V x Z L N l m : ℝ} (hV : V = max (max (max (x ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m)) (x ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2)))) (max (x * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m)) (L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2))))) (x ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m)))) (hx : 0 ≤ x) (hxZ : x ≤ Z) (hL : 0 ≤ L) (hN : 0 < N) (hl : 0 < l)
    (hm : 0 < m) :
    V ≤
      (Z ^ ((3 : ℝ) / 2) * L ^ 4 / (N ^ 2 * l ^ 2 * m)) + (Z ^ ((1 : ℝ) / 2) * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2))) + (Z * L ^ 3 / (N ^ ((3 : ℝ) / 2) * l ^ ((3 : ℝ) / 2) * m)) + (L ^ 2 / (N * l * m ^ ((3 : ℝ) / 2))) + (Z ^ ((1 : ℝ) / 2) * L ^ 2 / (N * Real.sqrt (l * m))) := by
  rw [hV]; exact vrate_le hx hxZ hL hN hl hm

lemma brate_le' {V x Z L N l m b Kb α : ℝ} (hV : V = max (max (L ^ 2 / (N * l * m ^ 2)) (L ^ 2 * x / (N * Real.sqrt (l * m)))) (L ^ 2 * x ^ ((1 : ℝ) / 2) / (N * l * m)) * b) (hx : 0 ≤ x) (hxZ : x ≤ Z) (hL : 0 ≤ L) (hN : 0 < N)
    (hl : 0 < l) (hm : 0 < m) (hb : 0 ≤ b) (hbK : b ≤ Kb * l ^ α) :
    V ≤
      ((L ^ 2 / (N * l * m ^ 2)) + (L ^ 2 * Z / (N * Real.sqrt (l * m))) + (L ^ 2 * Z ^ ((1 : ℝ) / 2) / (N * l * m))) * (Kb * l ^ α) := by
  rw [hV]; exact brate_le hx hxZ hL hN hl hm hb hbK

lemma ndz_bound {κz L nz m Cz K X : ℝ} (hL1 : 1 ≤ L) (hnz : L * nz ≤ L * (Cz * (K * X)))
    (hm : 1 / m ≤ K * X) (hK : 0 ≤ K) (hX : 0 ≤ X) (hCz : 0 ≤ Cz) :
    64 * κz ^ 2 * L * max (L * nz) (1 / m) ≤ 64 * κz ^ 2 * (Cz + 1) * K * L ^ 2 * X := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hKX : 0 ≤ K * X := mul_nonneg hK hX
  have hp : 0 ≤ L * (Cz * (K * X)) := mul_nonneg hL0 (mul_nonneg hCz hKX)
  have hmx : max (L * nz) (1 / m) ≤ L * (Cz * (K * X)) + K * X :=
    max_le (hnz.trans (le_add_of_nonneg_right hKX)) (hm.trans (le_add_of_nonneg_left hp))
  have hLL : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
  have h64 : 0 ≤ 64 * κz ^ 2 * L := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hL0
  have e1 := mul_le_mul_of_nonneg_left hmx h64
  have e3 : (64 * κz ^ 2 * (K * X)) * (Cz * L ^ 2 + L) ≤
      (64 * κz ^ 2 * (K * X)) * ((Cz + 1) * L ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hKX)
    rw [add_mul, one_mul]; exact add_le_add le_rfl hLL
  calc 64 * κz ^ 2 * L * max (L * nz) (1 / m) ≤ 64 * κz ^ 2 * L * (L * (Cz * (K * X)) + K * X) := e1
    _ = (64 * κz ^ 2 * (K * X)) * (Cz * L ^ 2 + L) := by ring
    _ ≤ (64 * κz ^ 2 * (K * X)) * ((Cz + 1) * L ^ 2) := e3
    _ = 64 * κz ^ 2 * (Cz + 1) * K * L ^ 2 * X := by ring

lemma none_bound {κz nz m c0' K X L : ℝ} (hc0' : 0 < c0') (hnz : nz = 0 ∨ c0' ≤ nz) (hm0 : 0 < m)
    (hm1 : m < 1) (hmK : m⁻¹ ^ 3 ≤ K * X) (hL1 : 1 ≤ L) (hK : 0 ≤ K) (hX : 0 ≤ X) :
    16 * κz ^ 2 / nz / m ^ 2 ≤ 16 * κz ^ 2 / c0' * K * L ^ 2 * X := by
  have hR : 0 ≤ 16 * κz ^ 2 / c0' * K * L ^ 2 * X := by positivity
  rcases hnz with h0 | hlow
  · rw [h0, div_zero, zero_div]; exact hR
  have hnzp : 0 < nz := lt_of_lt_of_le hc0' hlow
  have hmi1 : 1 ≤ m⁻¹ := (one_le_inv₀ hm0).2 hm1.le
  have hm2 : m⁻¹ ^ 2 ≤ m⁻¹ ^ 3 := pow_le_pow_right₀ hmi1 (by norm_num)
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  calc 16 * κz ^ 2 / nz / m ^ 2 ≤ 16 * κz ^ 2 / c0' / m ^ 2 := by gcongr
    _ = 16 * κz ^ 2 / c0' * m⁻¹ ^ 2 := by field_simp
    _ ≤ 16 * κz ^ 2 / c0' * (K * X) := mul_le_mul_of_nonneg_left (hm2.trans hmK) (by positivity)
    _ = 16 * κz ^ 2 / c0' * K * 1 * X := by ring
    _ ≤ 16 * κz ^ 2 / c0' * K * L ^ 2 * X := by gcongr

lemma ntwo_bound {kk κx κz L nz Cz m l K X : ℝ} (hm0 : 0 < m) (hml : m ≤ l) (hm1 : m < 1)
    (hsq : Real.sqrt nz ≤ Real.sqrt Cz * m⁻¹) (hmK : m⁻¹ ^ 3 ≤ K * X) (hL : 0 ≤ L)
    (hκz : 0 ≤ κz) :
    128 * L ^ 2 * max (max (kk ^ 2 * (κz * Real.sqrt nz + 4) / (l * m))
        (8 * κz ^ 4 * κx ^ 2 / (l * m ^ 2)))
      (max (8 * kk ^ 2 / (l * m)) (32 * kk ^ 2 * κx ^ 2 / (l ^ 2 * m))) ≤
    128 * (kk ^ 2 * (κz * Real.sqrt Cz + 4) + 8 * κz ^ 4 * κx ^ 2 + 8 * kk ^ 2 +
      32 * kk ^ 2 * κx ^ 2) * K * L ^ 2 * X := by
  have hl : 0 < l := lt_of_lt_of_le hm0 hml
  have hmi1 : 1 ≤ m⁻¹ := (one_le_inv₀ hm0).2 hm1.le
  have hm2 : m⁻¹ ^ 2 ≤ m⁻¹ ^ 3 := pow_le_pow_right₀ hmi1 (by norm_num)
  have hlm' : 1 / (l * m) ≤ m⁻¹ ^ 2 := by
    calc 1 / (l * m) ≤ 1 / (m * m) := one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right hml hm0.le)
      _ = m⁻¹ ^ 2 := by field_simp
  have hlm : 1 / (l * m) ≤ m⁻¹ ^ 3 := hlm'.trans hm2
  have hlm2 : 1 / (l * m ^ 2) ≤ m⁻¹ ^ 3 := by
    calc 1 / (l * m ^ 2) ≤ 1 / (m * m ^ 2) := one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right hml (by positivity))
      _ = m⁻¹ ^ 3 := by field_simp
  have hl2m : 1 / (l ^ 2 * m) ≤ m⁻¹ ^ 3 := by
    calc 1 / (l ^ 2 * m) ≤ 1 / (m ^ 2 * m) := one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0.le hml 2) hm0.le)
      _ = m⁻¹ ^ 3 := by field_simp
  have hk0 : 0 ≤ kk ^ 2 := sq_nonneg _
  have e1 : kk ^ 2 * (κz * Real.sqrt nz + 4) / (l * m) ≤
      kk ^ 2 * (κz * Real.sqrt Cz + 4) * m⁻¹ ^ 3 := by
    rw [div_eq_mul_one_div]
    have hin : κz * Real.sqrt nz + 4 ≤ (κz * Real.sqrt Cz + 4) * m⁻¹ := by
      have := mul_le_mul_of_nonneg_left hsq hκz
      nlinarith [Real.sqrt_nonneg Cz]
    calc kk ^ 2 * (κz * Real.sqrt nz + 4) * (1 / (l * m))
        ≤ kk ^ 2 * ((κz * Real.sqrt Cz + 4) * m⁻¹) * m⁻¹ ^ 2 := by
          gcongr
      _ = kk ^ 2 * (κz * Real.sqrt Cz + 4) * m⁻¹ ^ 3 := by ring
  have e2 : 8 * κz ^ 4 * κx ^ 2 / (l * m ^ 2) ≤ 8 * κz ^ 4 * κx ^ 2 * m⁻¹ ^ 3 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlm2 (by positivity)
  have e3 : 8 * kk ^ 2 / (l * m) ≤ 8 * kk ^ 2 * m⁻¹ ^ 3 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlm (by positivity)
  have e4 : 32 * kk ^ 2 * κx ^ 2 / (l ^ 2 * m) ≤ 32 * kk ^ 2 * κx ^ 2 * m⁻¹ ^ 3 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hl2m (by positivity)
  have p1 : 0 ≤ kk ^ 2 * (κz * Real.sqrt Cz + 4) * m⁻¹ ^ 3 := by positivity
  have p2 : 0 ≤ 8 * κz ^ 4 * κx ^ 2 * m⁻¹ ^ 3 := by positivity
  have p3 : 0 ≤ 8 * kk ^ 2 * m⁻¹ ^ 3 := by positivity
  have p4 : 0 ≤ 32 * kk ^ 2 * κx ^ 2 * m⁻¹ ^ 3 := by positivity
  set Q := kk ^ 2 * (κz * Real.sqrt Cz + 4) + 8 * κz ^ 4 * κx ^ 2 + 8 * kk ^ 2 +
      32 * kk ^ 2 * κx ^ 2 with hQ
  have hmx : max (max (kk ^ 2 * (κz * Real.sqrt nz + 4) / (l * m))
        (8 * κz ^ 4 * κx ^ 2 / (l * m ^ 2)))
      (max (8 * kk ^ 2 / (l * m)) (32 * kk ^ 2 * κx ^ 2 / (l ^ 2 * m))) ≤ Q * m⁻¹ ^ 3 := by
    have eQ : Q * m⁻¹ ^ 3 = kk ^ 2 * (κz * Real.sqrt Cz + 4) * m⁻¹ ^ 3 +
        8 * κz ^ 4 * κx ^ 2 * m⁻¹ ^ 3 + 8 * kk ^ 2 * m⁻¹ ^ 3 + 32 * kk ^ 2 * κx ^ 2 * m⁻¹ ^ 3 := by
      rw [hQ]; ring
    rw [eQ]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
  have hQ0 : 0 ≤ Q := by positivity
  calc _ ≤ 128 * L ^ 2 * (Q * m⁻¹ ^ 3) := mul_le_mul_of_nonneg_left hmx (by positivity)
    _ ≤ 128 * L ^ 2 * (Q * (K * X)) := by gcongr
    _ = 128 * Q * K * L ^ 2 * X := by ring

lemma final_rate {w w' N p q L Ksum CE cm mt ε : ℝ} (hw : w ≤ w') (hN : 1 ≤ N)
    (htot : Real.sqrt N * p * w' ≤ Ksum * L ^ 4 * N ^ (-ε / 2)) (hpq : p * q = 1) (hq0 : 0 ≤ q)
    (hq : q ≤ Real.sqrt mt / Real.sqrt cm) (hL4 : L ^ 4 ≤ N ^ (ε / 4)) (hCE : 0 < CE)
    (hKsum : 0 < Ksum) (hcm : 0 < cm) :
    Real.sqrt N * (CE * w) ≤ (CE * Ksum / Real.sqrt cm + 1) * N ^ (-(ε / 4)) * Real.sqrt mt := by
  have hN0 : 0 < N := by linarith
  have hs : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hscm : 0 < Real.sqrt cm := Real.sqrt_pos.2 hcm
  have h1 : Real.sqrt N * w ≤ Real.sqrt N * w' := mul_le_mul_of_nonneg_left hw hs
  have h2 : Real.sqrt N * w' = Real.sqrt N * p * w' * q := by
    calc Real.sqrt N * w' = Real.sqrt N * w' * (p * q) := by rw [hpq, mul_one]
      _ = _ := by ring
  have h3 : Real.sqrt N * p * w' * q ≤ Ksum * L ^ 4 * N ^ (-ε / 2) * q :=
    mul_le_mul_of_nonneg_right htot hq0
  have hNe : N ^ (ε / 4) * N ^ (-ε / 2) = N ^ (-(ε / 4)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have h4 : Ksum * L ^ 4 * N ^ (-ε / 2) * q ≤ Ksum * N ^ (-(ε / 4)) * q := by
    rw [← hNe]
    have : 0 ≤ N ^ (-ε / 2) := Real.rpow_nonneg hN0.le _
    have := mul_le_mul_of_nonneg_right hL4 this
    have := mul_le_mul_of_nonneg_left this hKsum.le
    have := mul_le_mul_of_nonneg_right this hq0
    calc Ksum * L ^ 4 * N ^ (-ε / 2) * q = Ksum * (L ^ 4 * N ^ (-ε / 2)) * q := by ring
      _ ≤ Ksum * (N ^ (ε / 4) * N ^ (-ε / 2)) * q := this
      _ = _ := by ring
  have hP : 0 ≤ N ^ (-(ε / 4)) := Real.rpow_nonneg hN0.le _
  have h5 : Ksum * N ^ (-(ε / 4)) * q ≤ Ksum * N ^ (-(ε / 4)) * (Real.sqrt mt / Real.sqrt cm) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have hmain : Real.sqrt N * w ≤ Ksum * N ^ (-(ε / 4)) * (Real.sqrt mt / Real.sqrt cm) := by
    linarith
  have hsm : 0 ≤ Real.sqrt mt := Real.sqrt_nonneg _
  calc Real.sqrt N * (CE * w) = CE * (Real.sqrt N * w) := by ring
    _ ≤ CE * (Ksum * N ^ (-(ε / 4)) * (Real.sqrt mt / Real.sqrt cm)) :=
      mul_le_mul_of_nonneg_left hmain hCE.le
    _ = (CE * Ksum / Real.sqrt cm) * N ^ (-(ε / 4)) * Real.sqrt mt := by field_simp
    _ ≤ (CE * Ksum / Real.sqrt cm + 1) * N ^ (-(ε / 4)) * Real.sqrt mt := by
      have : 0 ≤ N ^ (-(ε / 4)) * Real.sqrt mt := mul_nonneg hP hsm
      nlinarith


lemma thr_all {Cthr L N ε y : ℝ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hLle : L ≤ N ^ (ε / 16))
    (hC : Cthr ≤ N ^ (7 * ε / 8)) (hC0 : 0 ≤ Cthr) (hy : y ≤ Cthr * (L ^ 2 * N ^ (1 - ε))) :
    y ≤ N := by
  have hN0 : 0 < N := by linarith
  have hL2 : L ^ 2 ≤ N ^ (ε / 8) := by
    calc L ^ 2 ≤ (N ^ (ε / 16)) ^ 2 := pow_le_pow_left₀ hL hLle 2
      _ = N ^ (ε / 8) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  calc y ≤ Cthr * (L ^ 2 * N ^ (1 - ε)) := hy
    _ ≤ N ^ (7 * ε / 8) * (N ^ (ε / 8) * N ^ (1 - ε)) := by gcongr
    _ = N := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      ring_nf; exact Real.rpow_one _

lemma le_sum3_1 {A B C T y : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hy : y ≤ A * T) :
    y ≤ (A + B + C) * T := hy.trans (by nlinarith)
lemma le_sum3_2 {A B C T y : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hT : 0 ≤ T) (hy : y ≤ B * T) :
    y ≤ (A + B + C) * T := hy.trans (by nlinarith)
lemma le_sum3_3 {A B C T y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (hy : y ≤ C * T) :
    y ≤ (A + B + C) * T := hy.trans (by nlinarith)

end UniformKIV.GCB

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory Filter
open UniformKIV

namespace UniformKIV.FBA

section Mono

/-- Comparison of monomials `m^{-a} l^b` for `0 < m ≤ l ≤ 1`. -/
lemma mono_cmp {m l a a' b b' : ℝ} (hm : 0 < m) (hml : m ≤ l) (hl1 : l ≤ 1) (ha : a ≤ a')
    (hb : b' ≤ b + (a' - a)) : m ^ (-a) * l ^ b ≤ m ^ (-a') * l ^ b' := by
  have hl : 0 < l := hm.trans_le hml
  have e1 : m ^ (-a) = m ^ (-a') * m ^ (a' - a) := by
    rw [← Real.rpow_add hm]; ring_nf
  have h1 : m ^ (a' - a) ≤ l ^ (a' - a) := Real.rpow_le_rpow hm.le hml (by linarith)
  have h2 : l ^ (a' - a) * l ^ b ≤ l ^ b' := by
    rw [← Real.rpow_add hl]
    exact Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)
  rw [e1]
  have hm' : 0 ≤ m ^ (-a') := Real.rpow_nonneg hm.le _
  have hlb : 0 ≤ l ^ b := Real.rpow_nonneg hl.le _
  calc m ^ (-a') * m ^ (a' - a) * l ^ b ≤ m ^ (-a') * l ^ (a' - a) * l ^ b := by
        gcongr
    _ = m ^ (-a') * (l ^ (a' - a) * l ^ b) := by ring
    _ ≤ m ^ (-a') * l ^ b' := mul_le_mul_of_nonneg_left h2 hm'

/-- The common unit: `N^{-1/2} m^{-a} l^{b} l^{ρx/2} ≤ √K N^{-ε/2}` whenever
`m^{-2a} l^{2b+ρx} ≤ K N^{1-ε}`. -/
lemma unit_le {m l N K ε ρx a b : ℝ} (hm : 0 < m) (hl : 0 < l) (hN : 0 < N) (hK : 0 ≤ K)
    (hrow : m ^ (-(2 * a)) * l ^ (2 * b + ρx) ≤ K * N ^ (1 - ε)) :
    (Real.sqrt N)⁻¹ * (m ^ (-a) * l ^ b) * l ^ (ρx / 2) ≤ Real.sqrt K * N ^ (-ε / 2) := by
  have hL0 : 0 ≤ (Real.sqrt N)⁻¹ * (m ^ (-a) * l ^ b) * l ^ (ρx / 2) := by positivity
  have hR0 : 0 ≤ Real.sqrt K * N ^ (-ε / 2) := by positivity
  refine (pow_le_pow_iff_left₀ hL0 hR0 two_ne_zero).1 ?_
  have h1 : (m ^ (-a)) ^ 2 = m ^ (-(2 * a)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; congr 1; push_cast; ring
  have h2 : (l ^ b) ^ 2 * (l ^ (ρx / 2)) ^ 2 = l ^ (2 * b + ρx) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_mul hl.le,
      ← Real.rpow_add hl]
    congr 1; push_cast; ring
  have h3 : ((Real.sqrt N)⁻¹) ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hN.le]
  have e1 : ((Real.sqrt N)⁻¹ * (m ^ (-a) * l ^ b) * l ^ (ρx / 2)) ^ 2 =
      N⁻¹ * (m ^ (-(2 * a)) * l ^ (2 * b + ρx)) := by
    calc ((Real.sqrt N)⁻¹ * (m ^ (-a) * l ^ b) * l ^ (ρx / 2)) ^ 2
        = ((Real.sqrt N)⁻¹) ^ 2 * (m ^ (-a)) ^ 2 * ((l ^ b) ^ 2 * (l ^ (ρx / 2)) ^ 2) := by ring
      _ = N⁻¹ * (m ^ (-(2 * a)) * l ^ (2 * b + ρx)) := by rw [h1, h2, h3]; ring
  have h4 : (N ^ (-ε / 2)) ^ 2 = N⁻¹ * N ^ (1 - ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_neg_one, ← Real.rpow_add hN]
    congr 1; push_cast; ring
  have e2 : (Real.sqrt K * N ^ (-ε / 2)) ^ 2 = N⁻¹ * (K * N ^ (1 - ε)) := by
    rw [mul_pow, Real.sq_sqrt hK, h4]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hrow (inv_nonneg.2 hN.le)


/-- Monomials `m^{-a} l^{b}`. -/
noncomputable def mo (m l a b : ℝ) : ℝ := m ^ (-a) * l ^ b

lemma mo_nonneg {m l : ℝ} (hm : 0 < m) (hl : 0 < l) (a b : ℝ) : 0 ≤ mo m l a b := by
  unfold mo; positivity

lemma mo_mul {m l : ℝ} (hm : 0 < m) (hl : 0 < l) (a b a' b' : ℝ) :
    mo m l a b * mo m l a' b' = mo m l (a + a') (b + b') := by
  unfold mo
  rw [show -(a + a') = -a + -a' by ring, Real.rpow_add hm, Real.rpow_add hl]; ring

lemma mo_zero {m l : ℝ} : mo m l 0 0 = 1 := by unfold mo; simp

lemma inv_l {m l : ℝ} (hl : 0 < l) : 1 / l = mo m l 0 (-1) := by
  unfold mo; simp [Real.rpow_neg_one]

lemma inv_lsm {m l : ℝ} (hm : 0 < m) (hl : 0 < l) : 1 / (l * Real.sqrt m) = mo m l (1 / 2) (-1) := by
  unfold mo
  rw [Real.sqrt_eq_rpow, Real.rpow_neg_one, Real.rpow_neg hm.le]; field_simp

lemma inv_slm {m l : ℝ} (hm : 0 < m) (hl : 0 < l) :
    1 / Real.sqrt (l * m) = mo m l (1 / 2) (-1 / 2) := by
  unfold mo
  rw [Real.sqrt_mul hl.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_neg hm.le,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hl.le]
  field_simp

lemma inv_slm' {m l : ℝ} (hm : 0 < m) (hl : 0 < l) :
    1 / (Real.sqrt l * m) = mo m l 1 (-1 / 2) := by
  unfold mo
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hm.le, Real.rpow_one,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hl.le]
  field_simp

lemma sqrt_lm {m l : ℝ} (hm : 0 < m) (hl : 0 < l) :
    Real.sqrt (l * m) = mo m l (-1 / 2) (1 / 2) := by
  unfold mo
  rw [Real.sqrt_mul hl.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, show -(-1 / 2 : ℝ) = 1 / 2 by ring]
  ring

lemma mu_mhalf {m l : ℝ} : m ^ (-(1 : ℝ) / 2) = mo m l (1 / 2) 0 := by
  unfold mo; rw [Real.rpow_zero, mul_one]; congr 1; ring

section Rows

variable {m l N K ε ρx ρz α : ℝ} (hm : 0 < m) (hml : m ≤ l) (hl1 : l ≤ 1) (hN : 0 < N)
  (hK : 0 ≤ K)
include hm hml hl1 hN hK

lemma via7 (r7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * N ^ (1 - ε)) {a b : ℝ} (h1 : 2 * a ≤ 3)
    (h2 : -2 + ρx ≤ 2 * b + ρx + (3 - 2 * a)) :
    (Real.sqrt N)⁻¹ * mo m l a b * l ^ (ρx / 2) ≤ Real.sqrt K * N ^ (-ε / 2) :=
  unit_le hm (hm.trans_le hml) hN hK ((mono_cmp hm hml hl1 h1 h2).trans r7)

lemma via4 (r4 : m ^ (-4 : ℝ) * l ^ (2 * α - 2 + ρx) ≤ K * N ^ (1 - ε)) {a b : ℝ} (h1 : 2 * a ≤ 4)
    (h2 : 2 * α - 2 + ρx ≤ 2 * b + ρx + (4 - 2 * a)) :
    (Real.sqrt N)⁻¹ * mo m l a b * l ^ (ρx / 2) ≤ Real.sqrt K * N ^ (-ε / 2) :=
  unit_le hm (hm.trans_le hml) hN hK ((mono_cmp hm hml hl1 h1 h2).trans r4)

lemma via5 (r5 : m ^ (-(1 + 2 * ρz)) * l ^ (2 * α - 1 + ρx) ≤ K * N ^ (1 - ε)) {a b : ℝ}
    (h1 : 2 * a ≤ 1 + 2 * ρz) (h2 : 2 * α - 1 + ρx ≤ 2 * b + ρx + (1 + 2 * ρz - 2 * a)) :
    (Real.sqrt N)⁻¹ * mo m l a b * l ^ (ρx / 2) ≤ Real.sqrt K * N ^ (-ε / 2) :=
  unit_le hm (hm.trans_le hml) hN hK ((mono_cmp hm hml hl1 h1 h2).trans r5)

lemma via6 (r6 : m ^ (-(1 + ρz)) * l ^ (-3 / 2 + ρx / 2) ≤ K * N ^ (1 - ε)) {a b : ℝ}
    (h1 : 2 * a ≤ 1 + ρz) (h2 : -3 / 2 + ρx / 2 ≤ 2 * b + ρx + (1 + ρz - 2 * a)) :
    (Real.sqrt N)⁻¹ * mo m l a b * l ^ (ρx / 2) ≤ Real.sqrt K * N ^ (-ε / 2) :=
  unit_le hm (hm.trans_le hml) hN hK ((mono_cmp hm hml hl1 h1 h2).trans r6)

/-- Without the `l^{ρx/2}` weight (used for the Theorem E.1 part). -/
lemma via7' (r7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * N ^ (1 - ε)) {a b : ℝ} (h1 : 2 * a ≤ 3)
    (h2 : -2 + ρx ≤ 2 * b + (3 - 2 * a)) :
    (Real.sqrt N)⁻¹ * mo m l a b ≤ Real.sqrt K * N ^ (-ε / 2) := by
  have h := unit_le (ρx := 0) hm (hm.trans_le hml) hN hK
    ((mono_cmp hm hml hl1 h1 (by linarith : -2 + ρx ≤ 2 * b + 0 + (3 - 2 * a))).trans r7)
  unfold mo; simpa using h

end Rows

end Mono

end UniformKIV.FBA

namespace UniformKIV.FBA

section Core

variable {m l N K ε ρx ρz α L c : ℝ} (hm : 0 < m) (hml : m ≤ l) (hl1 : l ≤ 1) (hN : 1 ≤ N)
  (hε : 0 ≤ ε)
  (hK : 0 ≤ K) (hL : 1 ≤ L) (hc : 1 ≤ c) (hρx1 : 1 ≤ ρx) (hρx2 : ρx ≤ 2) (hρz1 : 1 ≤ ρz)
  (hα0 : 0 ≤ α)
  (r4 : m ^ (-4 : ℝ) * l ^ (2 * α - 2 + ρx) ≤ K * N ^ (1 - ε))
  (r5 : m ^ (-(1 + 2 * ρz)) * l ^ (2 * α - 1 + ρx) ≤ K * N ^ (1 - ε))
  (r6 : m ^ (-(1 + ρz)) * l ^ (-3 / 2 + ρx / 2) ≤ K * N ^ (1 - ε))
  (r7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * N ^ (1 - ε))
include hm hml hl1 hN hε hK hL hc

omit hml hl1 hK hε in
lemma Wnn : 0 ≤ Real.sqrt K * N ^ (-ε / 2) := by
  have : 0 < N := by linarith
  positivity

omit hm hml hl1 hK hL hc in
lemma Nle1 : N ^ (-ε / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)

/-- From a monomial bound with at most `c^5 L^4` to the common unit. -/
lemma shape0 {t : ℝ} {j p : ℕ} (hj : j ≤ 5) (hp : p ≤ 4) {a b : ℝ}
    (ht : t ≤ c ^ j * L ^ p * ((Real.sqrt N)⁻¹ * mo m l a b))
    (hu : (Real.sqrt N)⁻¹ * mo m l a b * l ^ (ρx / 2) ≤ Real.sqrt K * N ^ (-ε / 2)) :
    l ^ (ρx / 2) * t ≤ c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)) := by
  have hl : 0 < l := hm.trans_le hml
  have hlp : 0 ≤ l ^ (ρx / 2) := Real.rpow_nonneg hl.le _
  have hcj : c ^ j ≤ c ^ 5 := pow_le_pow_right₀ hc hj
  have hLp : L ^ p ≤ L ^ 4 := pow_le_pow_right₀ hL hp
  have hW := Wnn (K := K) (ε := ε) hm hN hL hc
  have h0 : 0 ≤ (Real.sqrt N)⁻¹ * mo m l a b := by have := mo_nonneg hm hl a b; positivity
  calc l ^ (ρx / 2) * t ≤ l ^ (ρx / 2) * (c ^ j * L ^ p * ((Real.sqrt N)⁻¹ * mo m l a b)) :=
        mul_le_mul_of_nonneg_left ht hlp
    _ = c ^ j * L ^ p * ((Real.sqrt N)⁻¹ * mo m l a b * l ^ (ρx / 2)) := by ring
    _ ≤ c ^ j * L ^ p * (Real.sqrt K * N ^ (-ε / 2)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)) := by gcongr


lemma shape {t k : ℝ} (hk : 0 ≤ k) {j p : ℕ} (hj : j ≤ 5) (hp : p ≤ 4) {a b : ℝ}
    (ht : t ≤ k * (c ^ j * L ^ p * ((Real.sqrt N)⁻¹ * mo m l a b)))
    (hu : (Real.sqrt N)⁻¹ * mo m l a b * l ^ (ρx / 2) ≤ Real.sqrt K * N ^ (-ε / 2)) :
    l ^ (ρx / 2) * t ≤ k * (c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
  have hl : 0 < l := hm.trans_le hml
  have hlp : 0 ≤ l ^ (ρx / 2) := Real.rpow_nonneg hl.le _
  have h := shape0 hm hml hl1 hN hε hK hL hc hj hp (le_refl _) hu
  calc l ^ (ρx / 2) * t ≤ l ^ (ρx / 2) * (k * (c ^ j * L ^ p * ((Real.sqrt N)⁻¹ * mo m l a b))) :=
        mul_le_mul_of_nonneg_left ht hlp
    _ = k * (l ^ (ρx / 2) * (c ^ j * L ^ p * ((Real.sqrt N)⁻¹ * mo m l a b))) := by ring
    _ ≤ k * (c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := mul_le_mul_of_nonneg_left h hk

/-- The `δ_B Δ_h` contribution. -/
lemma Dh_term {dB b Dh Dhml : ℝ} (hdB0 : 0 ≤ dB) (hdB2 : dB ≤ 1 / 2)
    (hdB : dB ≤ c * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l 1 (-1 / 2)))
    (hb0 : 0 ≤ b) (hb : b ≤ c * mo m l 0 α) (hDhml0 : 0 ≤ Dhml) (hDh : Dh ≤ b + Dhml)
    {ad bd : ℝ}
    (hD : l ^ (ρx / 2) * (Dhml * mo m l ad bd) ≤ 3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)))
    (hu : (Real.sqrt N)⁻¹ * mo m l (1 + ad) (α - 1 / 2 + bd) * l ^ (ρx / 2) ≤
      Real.sqrt K * N ^ (-ε / 2)) :
    l ^ (ρx / 2) * (dB * Dh * mo m l ad bd) ≤ 3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)) := by
  have hl : 0 < l := hm.trans_le hml
  have hlp : 0 ≤ l ^ (ρx / 2) := Real.rpow_nonneg hl.le _
  have hmo := mo_nonneg hm hl ad bd
  have hc0 : 0 ≤ c := by linarith
  have h1 : dB * b * mo m l ad bd ≤ 1 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 + ad) (α - 1 / 2 + bd))) := by
    calc dB * b * mo m l ad bd ≤ (c * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l 1 (-1 / 2))) * (c * mo m l 0 α) *
          mo m l ad bd := by
          have hX0 : 0 ≤ c * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l 1 (-1 / 2)) := by
            unfold mo; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul hdB hb hb0 hX0) hmo
      _ = c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * (mo m l 1 (-1 / 2) * mo m l 0 α * mo m l ad bd)) := by ring
      _ = 1 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 + ad) (α - 1 / 2 + bd))) := by
        rw [mo_mul hm hl, mo_mul hm hl]; ring_nf
  have t1 := shape hm hml hl1 hN hε hK hL hc zero_le_one (by norm_num : 2 ≤ 5) (by norm_num : 2 ≤ 4) h1 hu
  have hW := Wnn (K := K) (ε := ε) hm hN hL hc
  have e : l ^ (ρx / 2) * (dB * Dh * mo m l ad bd) ≤
      l ^ (ρx / 2) * (dB * b * mo m l ad bd) + dB * (l ^ (ρx / 2) * (Dhml * mo m l ad bd)) := by
    have : dB * Dh * mo m l ad bd ≤ dB * (b + Dhml) * mo m l ad bd := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left this hlp]
  have h2 : dB * (l ^ (ρx / 2) * (Dhml * mo m l ad bd)) ≤
      1 / 2 * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
    have h0 : 0 ≤ l ^ (ρx / 2) * (Dhml * mo m l ad bd) := by positivity
    calc dB * (l ^ (ρx / 2) * (Dhml * mo m l ad bd)) ≤ 1 / 2 * (l ^ (ρx / 2) * (Dhml * mo m l ad bd)) :=
          mul_le_mul_of_nonneg_right hdB2 h0
      _ ≤ 1 / 2 * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by gcongr
  have hX : 0 ≤ c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)) := by positivity
  linarith

/-- The `Δ_{h_{µ,λ}}` contribution, for each of the four denominators. -/
lemma Dhml_term {Dhml VB : ℝ} (hVB0 : 0 ≤ VB)
    (hDhml : Dhml ≤ c * L * ((Real.sqrt N)⁻¹ * (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2))) + VB)
    (hVB : l ^ (ρx / 2) * VB ≤ c * L ^ 4 * N ^ (-ε / 2) * (Real.sqrt N)⁻¹)
    {ad bd : ℝ}
    (h1 : (Real.sqrt N)⁻¹ * mo m l (1 / 2 + ad) (-1 / 2 + bd) * l ^ (ρx / 2) ≤
      Real.sqrt K * N ^ (-ε / 2))
    (h2 : (Real.sqrt N)⁻¹ * mo m l (1 + ad) (α - 1 / 2 + bd) * l ^ (ρx / 2) ≤
      Real.sqrt K * N ^ (-ε / 2))
    (h3 : (Real.sqrt N)⁻¹ * mo m l ad bd ≤ Real.sqrt K * N ^ (-ε / 2)) :
    l ^ (ρx / 2) * (Dhml * mo m l ad bd) ≤ 3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)) := by
  have hl : 0 < l := hm.trans_le hml
  have hlp : 0 ≤ l ^ (ρx / 2) := Real.rpow_nonneg hl.le _
  have hmo := mo_nonneg hm hl ad bd
  have hW := Wnn (K := K) (ε := ε) hm hN hL hc
  have hc0 : 0 ≤ c := by linarith
  have hs : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
  have e1 : mo m l (1 / 2) (-1 / 2) * mo m l ad bd = mo m l (1 / 2 + ad) (-1 / 2 + bd) :=
    mo_mul hm hl _ _ _ _
  have e2 : mo m l 1 (α - 1 / 2) * mo m l ad bd = mo m l (1 + ad) (α - 1 / 2 + bd) :=
    mo_mul hm hl _ _ _ _
  calc l ^ (ρx / 2) * (Dhml * mo m l ad bd)
      ≤ l ^ (ρx / 2) * ((c * L * ((Real.sqrt N)⁻¹ *
          (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2))) + VB) * mo m l ad bd) := by gcongr
    _ = c * L * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ad) (-1 / 2 + bd) * l ^ (ρx / 2)) +
        c * L * ((Real.sqrt N)⁻¹ * mo m l (1 + ad) (α - 1 / 2 + bd) * l ^ (ρx / 2)) +
        (l ^ (ρx / 2) * VB) * mo m l ad bd := by rw [← e1, ← e2]; ring
    _ ≤ c * L * (Real.sqrt K * N ^ (-ε / 2)) + c * L * (Real.sqrt K * N ^ (-ε / 2)) +
        (c * L ^ 4 * N ^ (-ε / 2) * (Real.sqrt N)⁻¹) * mo m l ad bd := by
        gcongr
    _ = c * L * (Real.sqrt K * N ^ (-ε / 2)) + c * L * (Real.sqrt K * N ^ (-ε / 2)) +
        c * L ^ 4 * N ^ (-ε / 2) * ((Real.sqrt N)⁻¹ * mo m l ad bd) := by ring
    _ ≤ c * L * (Real.sqrt K * N ^ (-ε / 2)) + c * L * (Real.sqrt K * N ^ (-ε / 2)) +
        c * L ^ 4 * N ^ (-ε / 2) * (Real.sqrt K * N ^ (-ε / 2)) := by gcongr
    _ ≤ 3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)) := by
        have hcL : c * L ≤ c ^ 5 * L ^ 4 := by
          gcongr
          · exact le_self_pow₀ hc (by norm_num)
          · exact le_self_pow₀ hL (by norm_num)
        have hcL4 : c * L ^ 4 ≤ c ^ 5 * L ^ 4 := by
          gcongr; exact le_self_pow₀ hc (by norm_num)
        have hN1 := Nle1 (ε := ε) hN hε
        have h3 : c * L ^ 4 * N ^ (-ε / 2) ≤ c ^ 5 * L ^ 4 := by
          calc c * L ^ 4 * N ^ (-ε / 2) ≤ c * L ^ 4 * 1 := by gcongr
            _ ≤ c ^ 5 * L ^ 4 := by rw [mul_one]; exact hcL4
        nlinarith [mul_le_mul_of_nonneg_right hcL hW, mul_le_mul_of_nonneg_right h3 hW]

end Core

end UniformKIV.FBA

namespace UniformKIV.FBA

section Core2

variable {m l N K ε ρx ρz α L c : ℝ} (hm : 0 < m) (hml : m ≤ l) (hl1 : l ≤ 1) (hN : 1 ≤ N)
  (hε : 0 ≤ ε) (hK : 0 ≤ K) (hL : 1 ≤ L) (hc : 1 ≤ c) (hρx1 : 1 ≤ ρx) (hρx2 : ρx ≤ 2)
  (hρz1 : 1 ≤ ρz) (hα0 : 0 ≤ α)
  (r4 : m ^ (-4 : ℝ) * l ^ (2 * α - 2 + ρx) ≤ K * N ^ (1 - ε))
  (r5 : m ^ (-(1 + 2 * ρz)) * l ^ (2 * α - 1 + ρx) ≤ K * N ^ (1 - ε))
  (r6 : m ^ (-(1 + ρz)) * l ^ (-3 / 2 + ρx / 2) ≤ K * N ^ (1 - ε))
  (r7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * N ^ (1 - ε))
include hm hml hl1 hN hε hK hL hc hρx1 hρx2 hρz1 hα0 r4 r5 r6 r7

set_option maxHeartbeats 1600000 in
/-- The rate core of Theorem F.1's bound, in monomial form. -/
lemma core_bound {g1 g2 dB dz dPz q1 q2 q3 q4 gp gpp b v Dh Dhml VB κ κx κz c60 : ℝ}
    (hg10 : 0 ≤ g1) (hg20 : 0 ≤ g2) (hdB0 : 0 ≤ dB) (hdz0 : 0 ≤ dz) (hdPz0 : 0 ≤ dPz)
    (hq10 : 0 ≤ q1) (hq20 : 0 ≤ q2) (hq30 : 0 ≤ q3) (hq40 : 0 ≤ q4) (hgp0 : 0 ≤ gp)
    (hgpp0 : 0 ≤ gpp) (hb0 : 0 ≤ b) (hv0 : 0 ≤ v) (hDh0 : 0 ≤ Dh) (hDhml0 : 0 ≤ Dhml) (hVB0 : 0 ≤ VB)
    (hκ0 : 0 ≤ κ) (hκx0 : 0 ≤ κx) (hκz0 : 0 ≤ κz) (hc600 : 0 ≤ c60) (hc60 : c60 ≤ 11)
    (hg1 : g1 ≤ c * L * (Real.sqrt N)⁻¹) (hg2 : g2 ≤ c * L * (Real.sqrt N)⁻¹)
    (hdB2 : dB ≤ 1 / 2) (hdB : dB ≤ c * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l 1 (-1 / 2)))
    (hdz : dz ≤ c * L * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) 0))
    (hdPz : dPz ≤ c * L * ((Real.sqrt N)⁻¹ * mo m l (1 / 2) 0))
    (hq1 : q1 ≤ c * L * mo m l (ρz / 2) 0) (hq2 : q2 ≤ c * L * mo m l (ρz / 2) 0)
    (hq3 : q3 ≤ c * L * mo m l (ρz / 2) 0) (hq4 : q4 ≤ c * L * mo m l (1 / 2) 0)
    (hgp : gp ≤ c * L) (hgpp : gpp ≤ c * L * mo m l (ρz / 2) 0)
    (hb : b ≤ c * mo m l 0 α) (hv : v ≤ c * mo m l 0 α)
    (hDhml : Dhml ≤ c * L * ((Real.sqrt N)⁻¹ * (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2))) + VB)
    (hVB : l ^ (ρx / 2) * VB ≤ c * L ^ 4 * N ^ (-ε / 2) * (Real.sqrt N)⁻¹)
    (hDh : Dh ≤ b + Dhml) :
    l ^ (ρx / 2) *
      ((2 * dB * Real.sqrt 14 * (g2 * q2) +
          c60 * (g1 * (b * q3 + gpp) + dPz * v * q2 + g1 * b * q2 + g2 * q2)) * mo m l 0 (-1) +
        (2 * dB * Real.sqrt 14 * (2 * κ * κx * Dh) +
          c60 * (κx * κ * Dhml + mo m l (1 / 2) 0 * g1 * v * q4)) * mo m l (1 / 2) (-1) +
        (2 * dB * Real.sqrt 14 * (κ * Dh + (1 / 2) * gp + (1 / 2) * g2 * q1 +
            2 * Dh * mo m l (-1 / 2) (1 / 2)) +
          c60 * (dz * (κ * b + gp) + (1 / 2) * κ * Dhml + dz * v * q4 + (1 / 2) * dPz * v * q1 +
            (1 / 2) * g1 * b * q1 + (1 / 2) * g2 * q1)) * mo m l (1 / 2) (-1 / 2) +
        (2 * dB * Real.sqrt 14 * ((1 / 2) * κz ^ 2 * κx * Dh) +
          c60 * ((1 / 2) * κx * κz ^ 2 * Dhml)) * mo m l 1 (-1 / 2)) ≤
      200 * (1 + κ + κ * κx + κx * κz ^ 2) * (c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
  have hl : 0 < l := hm.trans_le hml
  have hlp : 0 ≤ l ^ (ρx / 2) := Real.rpow_nonneg hl.le _
  have hN0 : 0 < N := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hs0 : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
  have h14 : Real.sqrt 14 ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h140 : 0 ≤ Real.sqrt 14 := Real.sqrt_nonneg _
  have hX0 := Wnn (K := K) (ε := ε) hm hN hL hc
  have hE0 : 0 ≤ c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)) := by positivity
  have mo0 : ∀ a b, 0 ≤ mo m l a b := fun a b => mo_nonneg hm hl a b
  -- row-derived units
  have v6 := fun {a b : ℝ} (h1 : 2 * a ≤ 1 + ρz) (h2 : -3 / 2 + ρx / 2 ≤ 2 * b + ρx + (1 + ρz - 2 * a)) =>
    via6 hm hml hl1 hN0 hK r6 h1 h2
  have v5 := fun {a b : ℝ} (h1 : 2 * a ≤ 1 + 2 * ρz)
      (h2 : 2 * α - 1 + ρx ≤ 2 * b + ρx + (1 + 2 * ρz - 2 * a)) =>
    via5 hm hml hl1 hN0 hK r5 h1 h2
  have v4 := fun {a b : ℝ} (h1 : 2 * a ≤ 4) (h2 : 2 * α - 2 + ρx ≤ 2 * b + ρx + (4 - 2 * a)) =>
    via4 hm hml hl1 hN0 hK r4 h1 h2
  have v7 := fun {a b : ℝ} (h1 : 2 * a ≤ 3) (h2 : -2 + ρx ≤ 2 * b + ρx + (3 - 2 * a)) =>
    via7 hm hml hl1 hN0 hK r7 h1 h2
  have v7' := fun {a b : ℝ} (h1 : 2 * a ≤ 3) (h2 : -2 + ρx ≤ 2 * b + (3 - 2 * a)) =>
    via7' hm hml hl1 hN0 hK r7 h1 h2
  have sh := fun {t k : ℝ} (hk : 0 ≤ k) {j p : ℕ} (hj : j ≤ 5) (hp : p ≤ 4) {a b : ℝ}
      (ht : t ≤ k * (c ^ j * L ^ p * ((Real.sqrt N)⁻¹ * mo m l a b)))
      (hu : (Real.sqrt N)⁻¹ * mo m l a b * l ^ (ρx / 2) ≤ Real.sqrt K * N ^ (-ε / 2)) =>
    shape hm hml hl1 hN hε hK hL hc hk hj hp ht hu
  -- Δ_{h_{µ,λ}} and δ_B Δ_h terms for the four denominators
  have dm := fun {ad bd : ℝ}
      (h1 : (Real.sqrt N)⁻¹ * mo m l (1 / 2 + ad) (-1 / 2 + bd) * l ^ (ρx / 2) ≤
        Real.sqrt K * N ^ (-ε / 2))
      (h2 : (Real.sqrt N)⁻¹ * mo m l (1 + ad) (α - 1 / 2 + bd) * l ^ (ρx / 2) ≤
        Real.sqrt K * N ^ (-ε / 2))
      (h3 : (Real.sqrt N)⁻¹ * mo m l ad bd ≤ Real.sqrt K * N ^ (-ε / 2)) =>
    Dhml_term hm hml hl1 hN hε hK hL hc hVB0 hDhml hVB h1 h2 h3
  have DB1 := dm (ad := 1 / 2) (bd := -1) (v7 (by norm_num) (by linarith only [hρx1, hρx2, hρz1, hα0]))
    (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0])) (v7' (by norm_num) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have DC1 := dm (ad := 1 / 2) (bd := -1 / 2) (v7 (by norm_num) (by linarith only [hρx1, hρx2, hρz1, hα0]))
    (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0])) (v7' (by norm_num) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have DD1 := dm (ad := 1) (bd := -1 / 2) (v7 (by norm_num) (by linarith only [hρx1, hρx2, hρz1, hα0]))
    (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0])) (v7' (by norm_num) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have D01 := dm (ad := 0) (bd := 0) (v7 (by norm_num) (by linarith only [hρx1, hρx2, hρz1, hα0]))
    (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0])) (v7' (by norm_num) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have hdh := fun {ad bd : ℝ}
      (hD : l ^ (ρx / 2) * (Dhml * mo m l ad bd) ≤ 3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)))
      (hu : (Real.sqrt N)⁻¹ * mo m l (1 + ad) (α - 1 / 2 + bd) * l ^ (ρx / 2) ≤
        Real.sqrt K * N ^ (-ε / 2)) =>
    Dh_term hm hml hl1 hN hε hK hL hc hdB0 hdB2 hdB hb0 hb hDhml0 hDh hD hu
  have DB2 := hdh DB1 (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have DC2 := hdh DC1 (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have DD2 := hdh DD1 (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have D02 := hdh D01 (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have m_a := mo0 (ρz / 2) 0
  have m_b := mo0 (1 / 2) 0
  have m_c := mo0 0 α
  have m_d := mo0 0 (-1)
  have m_e := mo0 (1 / 2) (-1)
  have m_f := mo0 (1 / 2) (-1 / 2)
  have m_g := mo0 1 (-1 / 2)
  have m_h := mo0 (-1 / 2) (1 / 2)
  have m_i := mo0 0 0
  have hd14 : dB * Real.sqrt 14 ≤ 1 / 2 * 4 := mul_le_mul hdB2 h14 h140 (by norm_num)
  have hd4 : 2 * dB * Real.sqrt 14 ≤ 4 := by linarith only [hd14]
  have hd2 : dB * Real.sqrt 14 ≤ 2 := by linarith only [hd14]
  have scal : ∀ {u U y Y : ℝ}, 0 ≤ u → u ≤ U → 0 ≤ y → y ≤ Y → u * y ≤ U * Y :=
    fun hu0 hu hy0 hy => mul_le_mul hu hy hy0 (hu0.trans hu)

  have eP1 : mo m l (ρz / 2) (0) * mo m l (0) (-1) = mo m l (ρz / 2) (-1) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP1 : 2 * dB * Real.sqrt 14 * (g2 * q2) * mo m l (0) (-1) ≤ 4 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (-1))) := by
    calc 2 * dB * Real.sqrt 14 * (g2 * q2) * mo m l (0) (-1)
        _ ≤ 4 * ((c * L * (Real.sqrt N)⁻¹) * (c * L * mo m l (ρz / 2) (0))) * mo m l (0) (-1) := by gcongr
        _ = 4 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (-1))) := by rw [← eP1]; ring
  have tP1 := sh (k := 4) (by positivity) (j := 2) (p := 2) (by norm_num) (by norm_num) hP1
    (v6 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP2 : mo m l (0) (α) * mo m l (ρz / 2) (0) * mo m l (0) (-1) = mo m l (ρz / 2) (α - 1) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP2 : c60 * (g1 * b * q3) * mo m l (0) (-1) ≤ 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (α - 1))) := by
    calc c60 * (g1 * b * q3) * mo m l (0) (-1)
        _ ≤ 11 * ((c * L * (Real.sqrt N)⁻¹) * (c * mo m l (0) (α)) * (c * L * mo m l (ρz / 2) (0))) * mo m l (0) (-1) := by gcongr
        _ = 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (α - 1))) := by rw [← eP2]; ring
  have tP2 := sh (k := 11) (by positivity) (j := 3) (p := 2) (by norm_num) (by norm_num) hP2
    (v6 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP3 : mo m l (ρz / 2) (0) * mo m l (0) (-1) = mo m l (ρz / 2) (-1) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP3 : c60 * (g1 * gpp) * mo m l (0) (-1) ≤ 11 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (-1))) := by
    calc c60 * (g1 * gpp) * mo m l (0) (-1)
        _ ≤ 11 * ((c * L * (Real.sqrt N)⁻¹) * (c * L * mo m l (ρz / 2) (0))) * mo m l (0) (-1) := by gcongr
        _ = 11 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (-1))) := by rw [← eP3]; ring
  have tP3 := sh (k := 11) (by positivity) (j := 2) (p := 2) (by norm_num) (by norm_num) hP3
    (v6 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP4 : mo m l (1 / 2) (0) * mo m l (0) (α) * mo m l (ρz / 2) (0) * mo m l (0) (-1) = mo m l (1 / 2 + ρz / 2) (α - 1) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP4 : c60 * (dPz * v * q2) * mo m l (0) (-1) ≤ 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (α - 1))) := by
    calc c60 * (dPz * v * q2) * mo m l (0) (-1)
        _ ≤ 11 * ((c * L * ((Real.sqrt N)⁻¹ * mo m l (1 / 2) (0))) * (c * mo m l (0) (α)) * (c * L * mo m l (ρz / 2) (0))) * mo m l (0) (-1) := by gcongr
        _ = 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (α - 1))) := by rw [← eP4]; ring
  have tP4 := sh (k := 11) (by positivity) (j := 3) (p := 2) (by norm_num) (by norm_num) hP4
    (v5 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP5 : mo m l (0) (α) * mo m l (ρz / 2) (0) * mo m l (0) (-1) = mo m l (ρz / 2) (α - 1) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP5 : c60 * (g1 * b * q2) * mo m l (0) (-1) ≤ 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (α - 1))) := by
    calc c60 * (g1 * b * q2) * mo m l (0) (-1)
        _ ≤ 11 * ((c * L * (Real.sqrt N)⁻¹) * (c * mo m l (0) (α)) * (c * L * mo m l (ρz / 2) (0))) * mo m l (0) (-1) := by gcongr
        _ = 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (α - 1))) := by rw [← eP5]; ring
  have tP5 := sh (k := 11) (by positivity) (j := 3) (p := 2) (by norm_num) (by norm_num) hP5
    (v6 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP6 : mo m l (ρz / 2) (0) * mo m l (0) (-1) = mo m l (ρz / 2) (-1) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP6 : c60 * (g2 * q2) * mo m l (0) (-1) ≤ 11 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (-1))) := by
    calc c60 * (g2 * q2) * mo m l (0) (-1)
        _ ≤ 11 * ((c * L * (Real.sqrt N)⁻¹) * (c * L * mo m l (ρz / 2) (0))) * mo m l (0) (-1) := by gcongr
        _ = 11 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (-1))) := by rw [← eP6]; ring
  have tP6 := sh (k := 11) (by positivity) (j := 2) (p := 2) (by norm_num) (by norm_num) hP6
    (v6 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP9 : mo m l (1 / 2) (0) * mo m l (0) (α) * mo m l (1 / 2) (0) * mo m l (1 / 2) (-1) = mo m l (3 / 2) (α - 1) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP9 : c60 * (mo m l (1 / 2) (0) * g1 * v * q4) * mo m l (1 / 2) (-1) ≤ 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (3 / 2) (α - 1))) := by
    calc c60 * (mo m l (1 / 2) (0) * g1 * v * q4) * mo m l (1 / 2) (-1)
        _ ≤ 11 * (mo m l (1 / 2) (0) * (c * L * (Real.sqrt N)⁻¹) * (c * mo m l (0) (α)) * (c * L * mo m l (1 / 2) (0))) * mo m l (1 / 2) (-1) := by gcongr
        _ = 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (3 / 2) (α - 1))) := by rw [← eP9]; ring
  have tP9 := sh (k := 11) (by positivity) (j := 3) (p := 2) (by norm_num) (by norm_num) hP9
    (v4 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP11 : mo m l (1) (-1 / 2) * mo m l (1 / 2) (-1 / 2) = mo m l (3 / 2) (-1) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP11 : 2 * dB * Real.sqrt 14 * ((1 / 2) * gp) * mo m l (1 / 2) (-1 / 2) ≤ 4 * (c ^ 2 * L ^ 3 * ((Real.sqrt N)⁻¹ * mo m l (3 / 2) (-1))) := by
    calc 2 * dB * Real.sqrt 14 * ((1 / 2) * gp) * mo m l (1 / 2) (-1 / 2)
        _ = Real.sqrt 14 * (dB * gp) * mo m l (1 / 2) (-1 / 2) := by ring
        _ ≤ 4 * ((c * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1) (-1 / 2))) * (c * L)) * mo m l (1 / 2) (-1 / 2) := by gcongr
        _ = 4 * (c ^ 2 * L ^ 3 * ((Real.sqrt N)⁻¹ * mo m l (3 / 2) (-1))) := by rw [← eP11]; ring
  have tP11 := sh (k := 4) (by positivity) (j := 2) (p := 3) (by norm_num) (by norm_num) hP11
    (v7 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP12 : mo m l (ρz / 2) (0) * mo m l (1 / 2) (-1 / 2) = mo m l (1 / 2 + ρz / 2) (-1 / 2) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP12 : 2 * dB * Real.sqrt 14 * ((1 / 2) * g2 * q1) * mo m l (1 / 2) (-1 / 2) ≤ 2 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (-1 / 2))) := by
    calc 2 * dB * Real.sqrt 14 * ((1 / 2) * g2 * q1) * mo m l (1 / 2) (-1 / 2)
        _ = dB * Real.sqrt 14 * (g2 * q1) * mo m l (1 / 2) (-1 / 2) := by ring
        _ ≤ 2 * ((c * L * (Real.sqrt N)⁻¹) * (c * L * mo m l (ρz / 2) (0))) * mo m l (1 / 2) (-1 / 2) := by gcongr
        _ = 2 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (-1 / 2))) := by rw [← eP12]; ring
  have tP12 := sh (k := 2) (by positivity) (j := 2) (p := 2) (by norm_num) (by norm_num) hP12
    (v6 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP14 : mo m l (ρz / 2) (0) * mo m l (0) (α) * mo m l (1 / 2) (-1 / 2) = mo m l (1 / 2 + ρz / 2) (α - 1 / 2) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP14 : c60 * (dz * κ * b) * mo m l (1 / 2) (-1 / 2) ≤ (11 * κ) * (c ^ 2 * L ^ 1 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (α - 1 / 2))) := by
    calc c60 * (dz * κ * b) * mo m l (1 / 2) (-1 / 2)
        _ ≤ 11 * ((c * L * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (0))) * κ * (c * mo m l (0) (α))) * mo m l (1 / 2) (-1 / 2) := by gcongr
        _ = (11 * κ) * (c ^ 2 * L ^ 1 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (α - 1 / 2))) := by rw [← eP14]; ring
  have tP14 := sh (k := (11 * κ)) (by positivity) (j := 2) (p := 1) (by norm_num) (by norm_num) hP14
    (v5 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP15 : mo m l (ρz / 2) (0) * mo m l (1 / 2) (-1 / 2) = mo m l (1 / 2 + ρz / 2) (-1 / 2) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP15 : c60 * (dz * gp) * mo m l (1 / 2) (-1 / 2) ≤ 11 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (-1 / 2))) := by
    calc c60 * (dz * gp) * mo m l (1 / 2) (-1 / 2)
        _ ≤ 11 * ((c * L * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (0))) * (c * L)) * mo m l (1 / 2) (-1 / 2) := by gcongr
        _ = 11 * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (-1 / 2))) := by rw [← eP15]; ring
  have tP15 := sh (k := 11) (by positivity) (j := 2) (p := 2) (by norm_num) (by norm_num) hP15
    (v6 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP17 : mo m l (ρz / 2) (0) * mo m l (0) (α) * mo m l (1 / 2) (0) * mo m l (1 / 2) (-1 / 2) = mo m l (1 + ρz / 2) (α - 1 / 2) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP17 : c60 * (dz * v * q4) * mo m l (1 / 2) (-1 / 2) ≤ 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 + ρz / 2) (α - 1 / 2))) := by
    calc c60 * (dz * v * q4) * mo m l (1 / 2) (-1 / 2)
        _ ≤ 11 * ((c * L * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) (0))) * (c * mo m l (0) (α)) * (c * L * mo m l (1 / 2) (0))) * mo m l (1 / 2) (-1 / 2) := by gcongr
        _ = 11 * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 + ρz / 2) (α - 1 / 2))) := by rw [← eP17]; ring
  have tP17 := sh (k := 11) (by positivity) (j := 3) (p := 2) (by norm_num) (by norm_num) hP17
    (v5 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP18 : mo m l (1 / 2) (0) * mo m l (0) (α) * mo m l (ρz / 2) (0) * mo m l (1 / 2) (-1 / 2) = mo m l (1 + ρz / 2) (α - 1 / 2) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP18 : c60 * ((1 / 2) * dPz * v * q1) * mo m l (1 / 2) (-1 / 2) ≤ (11 / 2) * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 + ρz / 2) (α - 1 / 2))) := by
    calc c60 * ((1 / 2) * dPz * v * q1) * mo m l (1 / 2) (-1 / 2)
        _ ≤ 11 * ((1 / 2) * (c * L * ((Real.sqrt N)⁻¹ * mo m l (1 / 2) (0))) * (c * mo m l (0) (α)) * (c * L * mo m l (ρz / 2) (0))) * mo m l (1 / 2) (-1 / 2) := by gcongr
        _ = (11 / 2) * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 + ρz / 2) (α - 1 / 2))) := by rw [← eP18]; ring
  have tP18 := sh (k := (11 / 2)) (by positivity) (j := 3) (p := 2) (by norm_num) (by norm_num) hP18
    (v5 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP19 : mo m l (0) (α) * mo m l (ρz / 2) (0) * mo m l (1 / 2) (-1 / 2) = mo m l (1 / 2 + ρz / 2) (α - 1 / 2) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP19 : c60 * ((1 / 2) * g1 * b * q1) * mo m l (1 / 2) (-1 / 2) ≤ (11 / 2) * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (α - 1 / 2))) := by
    calc c60 * ((1 / 2) * g1 * b * q1) * mo m l (1 / 2) (-1 / 2)
        _ ≤ 11 * ((1 / 2) * (c * L * (Real.sqrt N)⁻¹) * (c * mo m l (0) (α)) * (c * L * mo m l (ρz / 2) (0))) * mo m l (1 / 2) (-1 / 2) := by gcongr
        _ = (11 / 2) * (c ^ 3 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (α - 1 / 2))) := by rw [← eP19]; ring
  have tP19 := sh (k := (11 / 2)) (by positivity) (j := 3) (p := 2) (by norm_num) (by norm_num) hP19
    (v5 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have eP20 : mo m l (ρz / 2) (0) * mo m l (1 / 2) (-1 / 2) = mo m l (1 / 2 + ρz / 2) (-1 / 2) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have hP20 : c60 * ((1 / 2) * g2 * q1) * mo m l (1 / 2) (-1 / 2) ≤ (11 / 2) * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (-1 / 2))) := by
    calc c60 * ((1 / 2) * g2 * q1) * mo m l (1 / 2) (-1 / 2)
        _ ≤ 11 * ((1 / 2) * (c * L * (Real.sqrt N)⁻¹) * (c * L * mo m l (ρz / 2) (0))) * mo m l (1 / 2) (-1 / 2) := by gcongr
        _ = (11 / 2) * (c ^ 2 * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2 + ρz / 2) (-1 / 2))) := by rw [← eP20]; ring
  have tP20 := sh (k := (11 / 2)) (by positivity) (j := 2) (p := 2) (by norm_num) (by norm_num) hP20
    (v6 (by linarith only [hρx1, hρx2, hρz1, hα0]) (by linarith only [hρx1, hρx2, hρz1, hα0]))
  have tP7 : l ^ (ρx / 2) * (2 * dB * Real.sqrt 14 * (2 * κ * κx * Dh) * mo m l (1 / 2) (-1)) ≤ 16 * (κ * κx) * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
    rw [show l ^ (ρx / 2) * (2 * dB * Real.sqrt 14 * (2 * κ * κx * Dh) * mo m l (1 / 2) (-1)) = (4 * Real.sqrt 14 * (κ * κx)) * (l ^ (ρx / 2) * (dB * Dh * mo m l (1 / 2) (-1))) by ring]
    exact scal (by positivity) (mul_le_mul_of_nonneg_right (by linarith only [h14, hc60]) (by positivity)) (by positivity) DB2
  have tP8 : l ^ (ρx / 2) * (c60 * (κx * κ * Dhml) * mo m l (1 / 2) (-1)) ≤ 11 * (κ * κx) * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
    rw [show l ^ (ρx / 2) * (c60 * (κx * κ * Dhml) * mo m l (1 / 2) (-1)) = (c60 * (κ * κx)) * (l ^ (ρx / 2) * (Dhml * mo m l (1 / 2) (-1))) by ring]
    exact scal (by positivity) (mul_le_mul_of_nonneg_right (by linarith only [h14, hc60]) (by positivity)) (by positivity) DB1
  have tP10 : l ^ (ρx / 2) * (2 * dB * Real.sqrt 14 * (κ * Dh) * mo m l (1 / 2) (-1 / 2)) ≤ 8 * κ * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
    rw [show l ^ (ρx / 2) * (2 * dB * Real.sqrt 14 * (κ * Dh) * mo m l (1 / 2) (-1 / 2)) = (2 * Real.sqrt 14 * κ) * (l ^ (ρx / 2) * (dB * Dh * mo m l (1 / 2) (-1 / 2))) by ring]
    exact scal (by positivity) (mul_le_mul_of_nonneg_right (by linarith only [h14, hc60]) (by positivity)) (by positivity) DC2
  have tP16 : l ^ (ρx / 2) * (c60 * ((1 / 2) * κ * Dhml) * mo m l (1 / 2) (-1 / 2)) ≤ 11 * (1 / 2) * κ * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
    rw [show l ^ (ρx / 2) * (c60 * ((1 / 2) * κ * Dhml) * mo m l (1 / 2) (-1 / 2)) = (c60 * (1 / 2) * κ) * (l ^ (ρx / 2) * (Dhml * mo m l (1 / 2) (-1 / 2))) by ring]
    exact scal (by positivity) (mul_le_mul_of_nonneg_right (by linarith only [h14, hc60]) (by positivity)) (by positivity) DC1
  have tP21 : l ^ (ρx / 2) * (2 * dB * Real.sqrt 14 * ((1 / 2) * κz ^ 2 * κx * Dh) * mo m l (1) (-1 / 2)) ≤ 4 * (κx * κz ^ 2) * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
    rw [show l ^ (ρx / 2) * (2 * dB * Real.sqrt 14 * ((1 / 2) * κz ^ 2 * κx * Dh) * mo m l (1) (-1 / 2)) = (Real.sqrt 14 * (κx * κz ^ 2)) * (l ^ (ρx / 2) * (dB * Dh * mo m l (1) (-1 / 2))) by ring]
    exact scal (by positivity) (mul_le_mul_of_nonneg_right (by linarith only [h14, hc60]) (by positivity)) (by positivity) DD2
  have tP22 : l ^ (ρx / 2) * (c60 * ((1 / 2) * κx * κz ^ 2 * Dhml) * mo m l (1) (-1 / 2)) ≤ 11 * (1 / 2) * (κx * κz ^ 2) * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
    rw [show l ^ (ρx / 2) * (c60 * ((1 / 2) * κx * κz ^ 2 * Dhml) * mo m l (1) (-1 / 2)) = (c60 * (1 / 2) * (κx * κz ^ 2)) * (l ^ (ρx / 2) * (Dhml * mo m l (1) (-1 / 2))) by ring]
    exact scal (by positivity) (mul_le_mul_of_nonneg_right (by linarith only [h14, hc60]) (by positivity)) (by positivity) DD1
  have e13 : mo m l (-1 / 2) (1 / 2) * mo m l (1 / 2) (-1 / 2) = mo m l (0) (0) := by simp only [mo_mul hm hl]; congr 1 <;> ring
  have tP13 : l ^ (ρx / 2) * (2 * dB * Real.sqrt 14 * (2 * Dh * mo m l (-1 / 2) (1 / 2)) * mo m l (1 / 2) (-1 / 2)) ≤ 16 * (3 * c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by
    rw [show l ^ (ρx / 2) * (2 * dB * Real.sqrt 14 * (2 * Dh * mo m l (-1 / 2) (1 / 2)) * mo m l (1 / 2) (-1 / 2)) =
      (4 * Real.sqrt 14) * (l ^ (ρx / 2) * (dB * Dh * (mo m l (-1 / 2) (1 / 2) * mo m l (1 / 2) (-1 / 2)))) by ring, e13]
    exact scal (by positivity) (by linarith only [h14]) (by positivity) D02
  have hk1 : 0 ≤ κ * (c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by positivity
  have hk2 : 0 ≤ κ * κx * (c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by positivity
  have hk3 : 0 ≤ κx * κz ^ 2 * (c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2))) := by positivity
  linarith [tP1, tP2, tP3, tP4, tP5, tP6, tP9, tP11, tP12, tP14, tP15, tP17, tP18, tP19, tP20, tP7, tP8, tP10, tP16, tP21, tP22, tP13, hE0, hk1, hk2, hk3]

end Core2

end UniformKIV.FBA

namespace UniformKIV.FBA

section Atoms

lemma mo_m {m l a : ℝ} : mo m l a 0 = m ^ (-a) := by unfold mo; rw [Real.rpow_zero, mul_one]

lemma inv_m' {m l : ℝ} : m⁻¹ = mo m l 1 0 := by rw [mo_m, Real.rpow_neg_one]

lemma inv_l' {m l : ℝ} : l⁻¹ = mo m l 0 (-1) := by
  unfold mo; rw [neg_zero, Real.rpow_zero, one_mul, Real.rpow_neg_one]

lemma inv_sm' {m l : ℝ} (hm : 0 < m) : (Real.sqrt m)⁻¹ = mo m l (1 / 2) 0 := by
  rw [mo_m, Real.sqrt_eq_rpow, Real.rpow_neg hm.le]

lemma inv_sl' {m l : ℝ} (hl : 0 < l) : (Real.sqrt l)⁻¹ = mo m l 0 (-1 / 2) := by
  unfold mo; rw [neg_zero, Real.rpow_zero, one_mul, Real.sqrt_eq_rpow,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hl.le]

lemma s_sq {N : ℝ} (hN : 1 ≤ N) : N⁻¹ = (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by linarith)]

lemma s_le_one {N : ℝ} (hN : 1 ≤ N) : (Real.sqrt N)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hN)

lemma mo_one_le {m l : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ mo m l a 0 := by
  rw [mo_m]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm hm1 (by linarith)

lemma sqrt_mo {m l : ℝ} (hm : 0 < m) (hl : 0 < l) (a b : ℝ) :
    Real.sqrt (mo m l a b) = mo m l (a / 2) (b / 2) := by
  unfold mo
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hl.le _),
    ← Real.rpow_mul hm.le, ← Real.rpow_mul hl.le]; ring_nf

lemma mo_sq {m l : ℝ} (hm : 0 < m) (hl : 0 < l) (a b : ℝ) :
    mo m l a b * mo m l a b = mo m l (2 * a) (2 * b) := by
  rw [mo_mul hm hl]; congr 1 <;> ring

lemma mo_le {m l : ℝ} (hm : 0 < m) (hml : m ≤ l) (hl1 : l ≤ 1) {a a' b b' : ℝ} (ha : a ≤ a')
    (hb : b' ≤ b + (a' - a)) : mo m l a b ≤ mo m l a' b' := mono_cmp hm hml hl1 ha hb

lemma mo_cong {m l a b a' b' : ℝ} (ha : a = a') (hb : b = b') : mo m l a b = mo m l a' b' := by
  rw [ha, hb]

variable {m l N K ε ρx ρz L : ℝ} (hm : 0 < m) (hml : m ≤ l) (hl1 : l ≤ 1) (hN : 1 ≤ N)
  (hK : 0 ≤ K) (hε : 0 ≤ ε) (hL : 1 ≤ L) (hρx1 : 1 ≤ ρx) (hρx2 : ρx ≤ 2) (hρz1 : 1 ≤ ρz)
  (hρz2 : ρz ≤ 2) (r7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * N ^ (1 - ε))

include hm hml hl1 hN hK hε r7 in
lemma us {a b : ℝ} (h1 : 2 * a ≤ 3) (h2 : -2 + ρx ≤ 2 * b + (3 - 2 * a)) :
    (Real.sqrt N)⁻¹ * mo m l a b ≤ Real.sqrt K := by
  have h := via7' hm hml hl1 (by linarith) hK r7 h1 h2
  have h3 : N ^ (-ε / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  calc _ ≤ _ := h
    _ ≤ Real.sqrt K * 1 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = _ := mul_one _

include hm hml hl1 hN hK hε r7 hρx2 hρz1 in
/-- `δz ≤ c L N^{-1/2} µ^{-ρz/2}`. -/
lemma dz_le {nz Cz κz : ℝ} (hL0 : 0 ≤ L) (hnz0 : 0 ≤ nz) (hnz : nz ≤ Cz * m ^ (-ρz))
    (hCz : 0 ≤ Cz) (hκz : 0 ≤ κz) :
    2 * κz * L * (Real.sqrt (nz / N) + 4 * κz / (N * m)) ≤
      (2 * κz * (Real.sqrt Cz + 4 * κz * Real.sqrt K)) * L *
        ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) 0) := by
  have hl : 0 < l := hm.trans_le hml
  have hs0 : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
  have hmo1 : 1 ≤ mo m l (ρz / 2) 0 := mo_one_le hm (hml.trans hl1) (by linarith)
  have hsq : Real.sqrt nz ≤ Real.sqrt Cz * mo m l (ρz / 2) 0 := by
    have e : Real.sqrt (Cz * m ^ (-ρz)) = Real.sqrt Cz * mo m l (ρz / 2) 0 := by
      rw [Real.sqrt_mul hCz, ← mo_m (l := l), sqrt_mo hm hl, zero_div]
    rw [← e]; exact Real.sqrt_le_sqrt hnz
  have h1 : Real.sqrt (nz / N) = Real.sqrt nz * (Real.sqrt N)⁻¹ := by
    rw [Real.sqrt_div hnz0, div_eq_mul_inv]
  have h2 : 4 * κz / (N * m) = 4 * κz * (Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹ * mo m l 1 0) := by
    rw [← inv_m', div_eq_mul_inv, mul_inv, s_sq hN]; ring
  have hu : (Real.sqrt N)⁻¹ * mo m l 1 0 ≤ Real.sqrt K * mo m l (ρz / 2) 0 :=
    (us hm hml hl1 hN hK hε r7 (by norm_num) (by linarith)).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) hmo1)
  rw [h1, h2]
  have A := mul_le_mul_of_nonneg_right hsq hs0
  have B := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 * κz * (Real.sqrt N)⁻¹)
  calc 2 * κz * L * (Real.sqrt nz * (Real.sqrt N)⁻¹ +
        4 * κz * (Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹ * mo m l 1 0)) ≤
      2 * κz * L * (Real.sqrt Cz * mo m l (ρz / 2) 0 * (Real.sqrt N)⁻¹ +
        4 * κz * (Real.sqrt N)⁻¹ * (Real.sqrt K * mo m l (ρz / 2) 0)) :=
        mul_le_mul_of_nonneg_left (add_le_add A B) (by positivity)
    _ = _ := by ring

include hm hml hl1 hN hK hε r7 hρx2 in
/-- `δ'z ≤ c L N^{-1/2} µ^{-1/2}`. -/
lemma dPz_le {tr κz : ℝ} (hL0 : 0 ≤ L) (htr : tr ≤ κz ^ 2 / m) :
    2 * L * (4 * κz ^ 2 / (Real.sqrt m * N) + Real.sqrt (κz ^ 2 * tr / N)) ≤
      (2 * (4 * κz ^ 2 * Real.sqrt K + κz ^ 2)) * L *
        ((Real.sqrt N)⁻¹ * mo m l (1 / 2) 0) := by
  have hl : 0 < l := hm.trans_le hml
  have hs0 : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
  have hmo1 : 1 ≤ mo m l (1 / 2) 0 := mo_one_le hm (hml.trans hl1) (by norm_num)
  have hmo0 : 0 ≤ mo m l (1 / 2) 0 := by linarith
  have h2 : 4 * κz ^ 2 / (Real.sqrt m * N) =
      4 * κz ^ 2 * (Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹ * mo m l (1 / 2) 0) := by
    rw [← inv_sm' hm, div_eq_mul_inv, mul_inv, s_sq hN]; ring
  have hsq : Real.sqrt (κz ^ 2 * tr / N) ≤ κz ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2) 0) := by
    have e : κz ^ 2 * (κz ^ 2 / m) / N =
        (κz ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2) 0)) ^ 2 := by
      have := mo_sq hm hl (1 / 2) 0
      rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, mul_zero, ← inv_m'] at this
      rw [div_eq_mul_inv, div_eq_mul_inv, s_sq hN, ← this]; ring
    calc Real.sqrt (κz ^ 2 * tr / N) ≤ Real.sqrt (κz ^ 2 * (κz ^ 2 / m) / N) := by
          apply Real.sqrt_le_sqrt
          have hN0 : 0 < N := by linarith
          gcongr
      _ = _ := by rw [e, Real.sqrt_sq (by positivity)]
  have hu : (Real.sqrt N)⁻¹ * mo m l (1 / 2) 0 ≤ Real.sqrt K * mo m l (1 / 2) 0 :=
    (us hm hml hl1 hN hK hε r7 (by norm_num) (by linarith)).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) hmo1)
  rw [h2]
  have B := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 * κz ^ 2 * (Real.sqrt N)⁻¹)
  calc 2 * L * (4 * κz ^ 2 * (Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹ * mo m l (1 / 2) 0) +
        Real.sqrt (κz ^ 2 * tr / N)) ≤
      2 * L * (4 * κz ^ 2 * (Real.sqrt N)⁻¹ * (Real.sqrt K * mo m l (1 / 2) 0) +
        κz ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (1 / 2) 0)) :=
        mul_le_mul_of_nonneg_left (add_le_add B hsq) (by positivity)
    _ = _ := by ring

end Atoms

end UniformKIV.FBA

namespace UniformKIV.FBA

section Atoms2

variable {m l N K ε ρx ρz L : ℝ} (hm : 0 < m) (hml : m ≤ l) (hl1 : l ≤ 1) (hN : 1 ≤ N)
  (hK : 0 ≤ K) (hε : 0 ≤ ε) (hL : 1 ≤ L) (hρx1 : 1 ≤ ρx) (hρx2 : ρx ≤ 2) (hρz1 : 1 ≤ ρz)
  (hρz2 : ρz ≤ 2) (r7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * N ^ (1 - ε))

include hm hml hl1 hN hK hε hρx2 r7 in
lemma u10 : (Real.sqrt N)⁻¹ * mo m l 1 0 ≤ Real.sqrt K :=
  us hm hml hl1 hN hK hε r7 (by norm_num) (by linarith)

include hm hml hl1 hN hK hε hρx2 r7 in
lemma u10sq : ((Real.sqrt N)⁻¹ * mo m l 1 0) ^ 2 ≤ K := by
  have hl : 0 < l := hm.trans_le hml
  have h := pow_le_pow_left₀ (by unfold mo; positivity) (u10 hm hml hl1 hN hK hε hρx2 r7) 2
  rwa [Real.sq_sqrt hK] at h

include hm hml hl1 hN hK hε hρx2 r7 in
lemma pB {B : ℝ} (hB : 0 ≤ B) : 2 * B / (m ^ 2 * N) ≤ 2 * B * K := by
  have e : 2 * B / (m ^ 2 * N) = 2 * B * ((Real.sqrt N)⁻¹ * mo m l 1 0) ^ 2 := by
    rw [← inv_m', div_eq_mul_inv, mul_inv, s_sq hN]; ring
  rw [e]; exact mul_le_mul_of_nonneg_left (u10sq hm hml hl1 hN hK hε hρx2 r7) (by positivity)

include hm hml hl1 hN hK hε hρx2 r7 in
lemma pC {C nz Cz : ℝ} (hC : 0 ≤ C) (hnz : nz ≤ Cz * m ^ (-ρz)) (hCz : 0 ≤ Cz) :
    Real.sqrt (C * nz / (m ^ 2 * N)) ≤
      Real.sqrt C * Real.sqrt Cz * Real.sqrt K * mo m l (ρz / 2) 0 := by
  have hl : 0 < l := hm.trans_le hml
  have hP0 : 0 ≤ mo m l (ρz / 2) 0 := mo_nonneg hm hl _ _
  have hx0 : 0 ≤ (Real.sqrt N)⁻¹ * mo m l 1 0 := by unfold mo; positivity
  have hPP : mo m l (ρz / 2) 0 * mo m l (ρz / 2) 0 = m ^ (-ρz) := by
    rw [mo_sq hm hl, ← mo_m (l := l)]; congr 1 <;> ring
  have e : C * (Cz * m ^ (-ρz)) / (m ^ 2 * N) =
      (Real.sqrt C * Real.sqrt Cz * mo m l (ρz / 2) 0 * ((Real.sqrt N)⁻¹ * mo m l 1 0)) ^ 2 := by
    rw [← inv_m', mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hCz, ← hPP,
      div_eq_mul_inv, mul_inv, s_sq hN]; ring
  have hN0 : 0 < N := by linarith
  calc Real.sqrt (C * nz / (m ^ 2 * N)) ≤ Real.sqrt (C * (Cz * m ^ (-ρz)) / (m ^ 2 * N)) := by
        apply Real.sqrt_le_sqrt; gcongr
    _ = Real.sqrt C * Real.sqrt Cz * mo m l (ρz / 2) 0 * ((Real.sqrt N)⁻¹ * mo m l 1 0) := by
        rw [e, Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt C * Real.sqrt Cz * mo m l (ρz / 2) 0 * Real.sqrt K :=
        mul_le_mul_of_nonneg_left (u10 hm hml hl1 hN hK hε hρx2 r7) (by positivity)
    _ = _ := by ring

include hm hml hl1 hN hK hε hρx2 r7 in
lemma pA {A dz cz : ℝ} (hA : 0 ≤ A) (hdz0 : 0 ≤ dz) (hdz2 : dz ≤ 1 / 2) (hcz : 0 ≤ cz)
    (hL0 : 0 ≤ L) (hdz : dz ≤ cz * L * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) 0)) :
    (A * dz * (1 + 2 * dz) / m) ^ 2 ≤ 4 * A ^ 2 * cz ^ 2 * K * L ^ 2 * mo m l ρz 0 := by
  have hl : 0 < l := hm.trans_le hml
  have hP0 : 0 ≤ mo m l (ρz / 2) 0 := mo_nonneg hm hl _ _
  have hM0 : 0 ≤ mo m l 1 0 := mo_nonneg hm hl _ _
  have hPP : mo m l (ρz / 2) 0 * mo m l (ρz / 2) 0 = mo m l ρz 0 := by
    rw [mo_sq hm hl]; congr 1 <;> ring
  have h0 : 0 ≤ A * dz * (1 + 2 * dz) / m := by positivity
  have h1 : A * dz * (1 + 2 * dz) / m ≤ 2 * A * cz * Real.sqrt K * L * mo m l (ρz / 2) 0 := by
    rw [div_eq_mul_inv, inv_m' (l := l)]
    have a1 : A * dz * (1 + 2 * dz) * mo m l 1 0 ≤ 2 * A * (dz * mo m l 1 0) := by
      have : 1 + 2 * dz ≤ 2 := by linarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg hA hdz0) hM0)
      linarith [show A * dz * (1 + 2 * dz) * mo m l 1 0 = A * dz * mo m l 1 0 * (1 + 2 * dz) by ring]
    have a2 : dz * mo m l 1 0 ≤ cz * L * mo m l (ρz / 2) 0 * ((Real.sqrt N)⁻¹ * mo m l 1 0) := by
      have := mul_le_mul_of_nonneg_right hdz hM0
      linarith [show cz * L * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) 0) * mo m l 1 0 =
        cz * L * mo m l (ρz / 2) 0 * ((Real.sqrt N)⁻¹ * mo m l 1 0) by ring]
    have a3 := mul_le_mul_of_nonneg_left (u10 hm hml hl1 hN hK hε hρx2 r7)
      (by positivity : 0 ≤ cz * L * mo m l (ρz / 2) 0)
    have a4 := mul_le_mul_of_nonneg_left (a2.trans a3) (by positivity : (0 : ℝ) ≤ 2 * A)
    linarith [show 2 * A * (cz * L * mo m l (ρz / 2) 0 * Real.sqrt K) =
      2 * A * cz * Real.sqrt K * L * mo m l (ρz / 2) 0 by ring]
  calc (A * dz * (1 + 2 * dz) / m) ^ 2 ≤ (2 * A * cz * Real.sqrt K * L * mo m l (ρz / 2) 0) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = 4 * A ^ 2 * cz ^ 2 * (Real.sqrt K) ^ 2 * L ^ 2 *
        (mo m l (ρz / 2) 0 * mo m l (ρz / 2) 0) := by ring
    _ = _ := by rw [Real.sq_sqrt hK, hPP]

include hm hml hl1 hN hK hε hρx2 r7 hL hρz1 in
/-- `δ'µ, δ''µ ≤ c L² µ^{-ρz}`. -/
lemma dmu_le {A B C D dz nz Cz cz : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdz0 : 0 ≤ dz) (hdz2 : dz ≤ 1 / 2) (hcz : 0 ≤ cz)
    (hdz : dz ≤ cz * L * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) 0))
    (hnz : nz ≤ Cz * m ^ (-ρz)) (hCz : 0 ≤ Cz) :
    2 * (A * dz * (1 + 2 * dz) / m) ^ 2 +
        4 * L * (2 * B / (m ^ 2 * N) + Real.sqrt (C * nz / (m ^ 2 * N))) + 2 * D * nz ≤
      (8 * A ^ 2 * cz ^ 2 * K + 8 * B * K + 4 * Real.sqrt C * Real.sqrt Cz * Real.sqrt K +
        2 * D * Cz) * L ^ 2 * mo m l ρz 0 := by
  have hl : 0 < l := hm.trans_le hml
  have hL0 : 0 ≤ L := by linarith
  have a := pA hm hml hl1 hN hK hε hρx2 r7 hA hdz0 hdz2 hcz hL0 hdz
  have b := pB hm hml hl1 hN hK hε hρx2 r7 hB
  have c := pC hm hml hl1 hN hK hε hρx2 r7 hC hnz hCz
  have hQ1 : 1 ≤ mo m l ρz 0 := mo_one_le hm (hml.trans hl1) (by linarith)
  have hPQ : mo m l (ρz / 2) 0 ≤ mo m l ρz 0 := mo_le hm hml hl1 (by linarith) (by linarith)
  have hP0 : 0 ≤ mo m l (ρz / 2) 0 := mo_nonneg hm hl _ _
  have hnzQ : nz ≤ Cz * mo m l ρz 0 := by rw [mo_m]; exact hnz
  have hLL : L ≤ L ^ 2 := by nlinarith
  have h1 : L ≤ L ^ 2 * mo m l ρz 0 := hLL.trans (le_mul_of_one_le_right (by positivity) hQ1)
  have h2 : L * mo m l (ρz / 2) 0 ≤ L ^ 2 * mo m l ρz 0 := mul_le_mul hLL hPQ hP0 (by positivity)
  have h3 : mo m l ρz 0 ≤ L ^ 2 * mo m l ρz 0 :=
    le_mul_of_one_le_left (by linarith) (by nlinarith)
  have hsC : 0 ≤ Real.sqrt C * Real.sqrt Cz * Real.sqrt K := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * B * K),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (Real.sqrt C * Real.sqrt Cz * Real.sqrt K)),
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * D * Cz),
    mul_le_mul_of_nonneg_left hnzQ (by positivity : 0 ≤ 2 * D),
    mul_le_mul_of_nonneg_left (add_le_add b c) (by positivity : 0 ≤ 4 * L)]

include hm hml hl1 hN hK hε hρx2 r7 hL hρz1 in
/-- `δ'''µ ≤ c L² µ^{-ρz}`. -/
lemma dmu3_le {B C D nz Cz : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hnz : nz ≤ Cz * m ^ (-ρz)) (hCz : 0 ≤ Cz) :
    2 * L * (2 * B / (m ^ 2 * N) + Real.sqrt (C * nz / (m ^ 2 * N))) + D * nz ≤
      (4 * B * K + 2 * Real.sqrt C * Real.sqrt Cz * Real.sqrt K + D * Cz) * L ^ 2 * mo m l ρz 0 := by
  have hl : 0 < l := hm.trans_le hml
  have hL0 : 0 ≤ L := by linarith
  have b := pB hm hml hl1 hN hK hε hρx2 r7 hB
  have c := pC hm hml hl1 hN hK hε hρx2 r7 hC hnz hCz
  have hQ1 : 1 ≤ mo m l ρz 0 := mo_one_le hm (hml.trans hl1) (by linarith)
  have hPQ : mo m l (ρz / 2) 0 ≤ mo m l ρz 0 := mo_le hm hml hl1 (by linarith) (by linarith)
  have hP0 : 0 ≤ mo m l (ρz / 2) 0 := mo_nonneg hm hl _ _
  have hnzQ : nz ≤ Cz * mo m l ρz 0 := by rw [mo_m]; exact hnz
  have hLL : L ≤ L ^ 2 := by nlinarith
  have h1 : L ≤ L ^ 2 * mo m l ρz 0 := hLL.trans (le_mul_of_one_le_right (by positivity) hQ1)
  have h2 : L * mo m l (ρz / 2) 0 ≤ L ^ 2 * mo m l ρz 0 := mul_le_mul hLL hPQ hP0 (by positivity)
  have h3 : mo m l ρz 0 ≤ L ^ 2 * mo m l ρz 0 :=
    le_mul_of_one_le_left (by linarith) (by nlinarith)
  have hsC : 0 ≤ Real.sqrt C * Real.sqrt Cz * Real.sqrt K := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * B * K),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (Real.sqrt C * Real.sqrt Cz * Real.sqrt K)),
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ D * Cz),
    mul_le_mul_of_nonneg_left hnzQ hD,
    mul_le_mul_of_nonneg_left (add_le_add b c) (by positivity : 0 ≤ 2 * L)]

include hm hml hl1 hN hK hε hρx2 r7 hL in
/-- `δ''''µ ≤ c L² µ^{-1}`. -/
lemma dmu4_le {tr κz : ℝ} (htr : tr ≤ κz ^ 2 / m) :
    κz ^ 2 * tr + 2 * L * (2 * κz ^ 4 / (m * N) + Real.sqrt (κz ^ 6 * tr / (m * N))) ≤
      (κz ^ 4 * (1 + 6 * Real.sqrt K)) * L ^ 2 * mo m l 1 0 := by
  have hl : 0 < l := hm.trans_le hml
  have hL0 : 0 ≤ L := by linarith
  have hN0 : 0 < N := by linarith
  have hM1 : 1 ≤ mo m l 1 0 := mo_one_le hm (hml.trans hl1) (by norm_num)
  have hs1 := s_le_one hN
  have hs0 : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
  have u := u10 hm hml hl1 hN hK hε hρx2 r7
  have hx0 : 0 ≤ (Real.sqrt N)⁻¹ * mo m l 1 0 := by unfold mo; positivity
  have a : κz ^ 2 * tr ≤ κz ^ 4 * mo m l 1 0 := by
    calc κz ^ 2 * tr ≤ κz ^ 2 * (κz ^ 2 / m) := mul_le_mul_of_nonneg_left htr (by positivity)
      _ = _ := by rw [div_eq_mul_inv, inv_m']; ring
  have b : 2 * κz ^ 4 / (m * N) ≤ 2 * κz ^ 4 * Real.sqrt K * mo m l 1 0 := by
    have e : 2 * κz ^ 4 / (m * N) = 2 * κz ^ 4 * (Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹ * mo m l 1 0) := by
      rw [← inv_m', div_eq_mul_inv, mul_inv, s_sq hN]; ring
    rw [e]
    have := mul_le_mul hs1 (u.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hM1)) hx0 zero_le_one
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * κz ^ 4)
    linarith [show 2 * κz ^ 4 * (Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹ * mo m l 1 0) =
      2 * κz ^ 4 * ((Real.sqrt N)⁻¹ * ((Real.sqrt N)⁻¹ * mo m l 1 0)) by ring]
  have c : Real.sqrt (κz ^ 6 * tr / (m * N)) ≤ κz ^ 4 * Real.sqrt K * mo m l 1 0 := by
    have e : κz ^ 6 * (κz ^ 2 / m) / (m * N) = (κz ^ 4 * ((Real.sqrt N)⁻¹ * mo m l 1 0)) ^ 2 := by
      rw [← inv_m', div_eq_mul_inv, div_eq_mul_inv, mul_inv, s_sq hN]; ring
    calc Real.sqrt (κz ^ 6 * tr / (m * N)) ≤ Real.sqrt (κz ^ 6 * (κz ^ 2 / m) / (m * N)) := by
          apply Real.sqrt_le_sqrt; gcongr
      _ = κz ^ 4 * ((Real.sqrt N)⁻¹ * mo m l 1 0) := by rw [e, Real.sqrt_sq (by positivity)]
      _ ≤ κz ^ 4 * (Real.sqrt K * mo m l 1 0) :=
          mul_le_mul_of_nonneg_left (u.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hM1))
            (by positivity)
      _ = _ := by ring
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hM0 : 0 ≤ mo m l 1 0 := by linarith
  have h1 : mo m l 1 0 ≤ L ^ 2 * mo m l 1 0 := le_mul_of_one_le_left hM0 (by nlinarith)
  have h2 : L * mo m l 1 0 ≤ L ^ 2 * mo m l 1 0 := mul_le_mul_of_nonneg_right hLL hM0
  have hk : 0 ≤ κz ^ 4 * Real.sqrt K := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κz ^ 4),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * (κz ^ 4 * Real.sqrt K)),
    mul_le_mul_of_nonneg_left (add_le_add b c) (by positivity : 0 ≤ 2 * L)]

include hN hL in
/-- `γ' ≤ 7 σ̄²κz² L²`. -/
lemma gp_le {σ κz : ℝ} :
    σ ^ 2 * κz ^ 2 + 2 * L * (2 * σ ^ 2 * κz ^ 2 / N + Real.sqrt (σ ^ 4 * κz ^ 4 / N)) ≤
      7 * σ ^ 2 * κz ^ 2 * L ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hx : 0 ≤ σ ^ 2 * κz ^ 2 := by positivity
  have a : 2 * σ ^ 2 * κz ^ 2 / N ≤ 2 * σ ^ 2 * κz ^ 2 := div_le_self (by positivity) hN
  have b : Real.sqrt (σ ^ 4 * κz ^ 4 / N) ≤ σ ^ 2 * κz ^ 2 := by
    calc Real.sqrt (σ ^ 4 * κz ^ 4 / N) ≤ Real.sqrt ((σ ^ 2 * κz ^ 2) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [show (σ ^ 2 * κz ^ 2) ^ 2 = σ ^ 4 * κz ^ 4 by ring]
          exact div_le_self (by positivity) hN
      _ = _ := Real.sqrt_sq hx
  have hLL : L ≤ L ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add a b) (by linarith : 0 ≤ 2 * L),
    mul_le_mul_of_nonneg_left hLL (by positivity : 0 ≤ 6 * (σ ^ 2 * κz ^ 2))]

include hm hml hl1 hN hK hε hρx2 r7 hL hρz1 in
/-- `γ'' ≤ c L² µ^{-ρz}`. -/
lemma gpp_le {σ κz nz Cz : ℝ} (hnz : nz ≤ Cz * m ^ (-ρz)) (hCz : 0 ≤ Cz) :
    σ ^ 2 * nz + 2 * L * (2 * σ ^ 2 * κz ^ 2 / m ^ 2 / N +
        Real.sqrt (σ ^ 4 * κz ^ 4 / m ^ 4 / N)) ≤
      (σ ^ 2 * Cz + 4 * σ ^ 2 * κz ^ 2 * K + 2 * σ ^ 2 * κz ^ 2 * Real.sqrt K) * L ^ 2 *
        mo m l ρz 0 := by
  have hl : 0 < l := hm.trans_le hml
  have hL0 : 0 ≤ L := by linarith
  have hQ1 : 1 ≤ mo m l ρz 0 := mo_one_le hm (hml.trans hl1) (by linarith)
  have hHQ : mo m l (1 / 2) 0 ≤ mo m l ρz 0 := mo_le hm hml hl1 (by linarith) (by linarith)
  have hH0 : 0 ≤ mo m l (1 / 2) 0 := mo_nonneg hm hl _ _
  have hnzQ : nz ≤ Cz * mo m l ρz 0 := by rw [mo_m]; exact hnz
  have a : 2 * σ ^ 2 * κz ^ 2 / m ^ 2 / N ≤ 2 * σ ^ 2 * κz ^ 2 * K := by
    have := pB hm hml hl1 hN hK hε hρx2 r7 (B := σ ^ 2 * κz ^ 2) (by positivity)
    calc 2 * σ ^ 2 * κz ^ 2 / m ^ 2 / N = 2 * (σ ^ 2 * κz ^ 2) / (m ^ 2 * N) := by
          rw [div_div]; ring
      _ ≤ 2 * (σ ^ 2 * κz ^ 2) * K := this
      _ = _ := by ring
  have u3 : (Real.sqrt N)⁻¹ * mo m l (3 / 2) 0 ≤ Real.sqrt K :=
    us hm hml hl1 hN hK hε r7 (by norm_num) (by linarith)
  have b : Real.sqrt (σ ^ 4 * κz ^ 4 / m ^ 4 / N) ≤
      σ ^ 2 * κz ^ 2 * Real.sqrt K * mo m l (1 / 2) 0 := by
    have hm2 : (m ^ 2)⁻¹ = mo m l (3 / 2) 0 * mo m l (1 / 2) 0 := by
      rw [mo_mul hm hl, show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num, show (0 + 0 : ℝ) = 0 by norm_num,
        mo_m, Real.rpow_neg hm.le]; norm_cast
    have e : σ ^ 4 * κz ^ 4 / m ^ 4 / N =
        (σ ^ 2 * κz ^ 2 * ((Real.sqrt N)⁻¹ * mo m l (3 / 2) 0) * mo m l (1 / 2) 0) ^ 2 := by
      rw [div_div, div_eq_mul_inv, mul_inv, show m ^ 4 = (m ^ 2) ^ 2 by ring, ← inv_pow, hm2,
        s_sq hN]; ring
    rw [e, Real.sqrt_sq (by unfold mo; positivity)]
    have := mul_le_mul_of_nonneg_left u3 (by positivity : 0 ≤ σ ^ 2 * κz ^ 2)
    have := mul_le_mul_of_nonneg_right this hH0
    linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have h1 : L ≤ L ^ 2 * mo m l ρz 0 := hLL.trans (le_mul_of_one_le_right (by positivity) hQ1)
  have h2 : L * mo m l (1 / 2) 0 ≤ L ^ 2 * mo m l ρz 0 := mul_le_mul hLL hHQ hH0 (by positivity)
  have h3 : mo m l ρz 0 ≤ L ^ 2 * mo m l ρz 0 :=
    le_mul_of_one_le_left (by linarith) (by nlinarith)
  have hk : 0 ≤ σ ^ 2 * κz ^ 2 * Real.sqrt K := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * σ ^ 2 * κz ^ 2 * K),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (σ ^ 2 * κz ^ 2 * Real.sqrt K)),
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ σ ^ 2 * Cz),
    mul_le_mul_of_nonneg_left hnzQ (by positivity : 0 ≤ σ ^ 2),
    mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity : 0 ≤ 2 * L)]

end Atoms2

end UniformKIV.FBA

namespace UniformKIV.FBA

section Atoms3

lemma sqrt_atom {x c L m l a : ℝ} (hm : 0 < m) (hl : 0 < l) (hx : x ≤ c * L ^ 2 * mo m l a 0)
    (hc : 0 ≤ c) (hL : 0 ≤ L) : Real.sqrt x ≤ Real.sqrt c * L * mo m l (a / 2) 0 := by
  calc Real.sqrt x ≤ Real.sqrt (c * L ^ 2 * mo m l a 0) := Real.sqrt_le_sqrt hx
    _ = Real.sqrt c * L * mo m l (a / 2) 0 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hc, Real.sqrt_sq hL, sqrt_mo hm hl,
        zero_div]

lemma sqrt_atom' {x c L : ℝ} (hx : x ≤ c * L ^ 2) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    Real.sqrt x ≤ Real.sqrt c * L := by
  calc Real.sqrt x ≤ Real.sqrt (c * L ^ 2) := Real.sqrt_le_sqrt hx
    _ = _ := by rw [Real.sqrt_mul hc, Real.sqrt_sq hL]

lemma ceta_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hL : 1 ≤ Real.log (2 / η)) :
    1 + Real.sqrt (2 * Real.log (1 / η)) ≤ 3 * Real.log (2 / η) := by
  have h1 : Real.log (1 / η) ≤ Real.log (2 / η) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have h2 : Real.sqrt (2 * Real.log (1 / η)) ≤ Real.sqrt (2 * Real.log (2 / η)) :=
    Real.sqrt_le_sqrt (by linarith)
  have h3 : Real.sqrt (2 * Real.log (2 / η)) ≤ 2 * Real.log (2 / η) := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

variable {m l N K ε ρx ρz L : ℝ} (hm : 0 < m) (hml : m ≤ l) (hl1 : l ≤ 1) (hN : 1 ≤ N)
  (hK : 0 ≤ K) (hε : 0 ≤ ε) (hL : 1 ≤ L) (hρx1 : 1 ≤ ρx) (hρx2 : ρx ≤ 2) (hρz1 : 1 ≤ ρz)
  (hρz2 : ρz ≤ 2) (r7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * N ^ (1 - ε))

include hm hml hl1 hN hK hε hL hρx2 hρz2 r7 in
/-- `δ_B / 3 = δ ≤ c L² N^{-1/2} µ^{-1} λ^{-1/2}` (Lemma E.10's `δ`). -/
lemma dop_le {κ κx κz dz cz g1 gz : ℝ} (hκ : 0 ≤ κ) (hκx : 0 ≤ κx) (hκz : 0 ≤ κz)
    (hdz0 : 0 ≤ dz) (hcz : 0 ≤ cz) (hdz : dz ≤ cz * L * ((Real.sqrt N)⁻¹ * mo m l (ρz / 2) 0))
    (hg1 : g1 = 8 * L * κ / Real.sqrt N) (hgz : gz = 8 * L * κz ^ 2 / Real.sqrt N) :
    (κ * dz * g1 + g1 ^ 2) / (l * m) + gz * κx / (2 * Real.sqrt l * m) +
        g1 / (2 * Real.sqrt (l * m)) + g1 * κx / (l * Real.sqrt m) ≤
      (8 * κ ^ 2 * cz * Real.sqrt K + 64 * κ ^ 2 * Real.sqrt K + 4 * κz ^ 2 * κx + 4 * κ +
        8 * κ * κx) * L ^ 2 * ((Real.sqrt N)⁻¹ * mo m l 1 (-1 / 2)) := by
  have hl : 0 < l := hm.trans_le hml
  have hL0 : 0 ≤ L := by linarith
  have hs0 : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = (Real.sqrt N)⁻¹ := ⟨_, rfl⟩
  rw [← hs] at hdz hs0 ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = s * mo m l 1 (-1 / 2) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg hs0 (mo_nonneg hm hl _ _)
  have e : (κ * dz * g1 + g1 ^ 2) / (l * m) + gz * κx / (2 * Real.sqrt l * m) +
      g1 / (2 * Real.sqrt (l * m)) + g1 * κx / (l * Real.sqrt m) =
      8 * κ ^ 2 * L * dz * s * (mo m l 0 (-1) * mo m l 1 0) +
        64 * L ^ 2 * κ ^ 2 * s * s * (mo m l 0 (-1) * mo m l 1 0) +
        4 * L * κz ^ 2 * κx * s * (mo m l 0 (-1 / 2) * mo m l 1 0) +
        4 * L * κ * s * (mo m l 0 (-1 / 2) * mo m l (1 / 2) 0) +
        8 * L * κ * κx * s * (mo m l 0 (-1) * mo m l (1 / 2) 0) := by
    rw [hg1, hgz, hs, Real.sqrt_mul hl.le, ← inv_l' (m := m), ← inv_m' (l := l), ← inv_sl' hl,
      ← inv_sm' hm]
    ring
  rw [e]
  have c1 : mo m l 0 (-1) * mo m l 1 0 = mo m l 1 (-1) := by
    rw [mo_mul hm hl]; congr 1 <;> ring
  have c2 : mo m l 0 (-1 / 2) * mo m l 1 0 = mo m l 1 (-1 / 2) := by
    rw [mo_mul hm hl]; congr 1 <;> ring
  have c3 : mo m l 0 (-1 / 2) * mo m l (1 / 2) 0 = mo m l (1 / 2) (-1 / 2) := by
    rw [mo_mul hm hl]; congr 1 <;> ring
  have c4 : mo m l 0 (-1) * mo m l (1 / 2) 0 = mo m l (1 / 2) (-1) := by
    rw [mo_mul hm hl]; congr 1 <;> ring
  rw [c1, c2, c3, c4]
  have u1 : s * mo m l (ρz / 2) (-1 / 2) ≤ Real.sqrt K := by
    rw [hs]; exact us hm hml hl1 hN hK hε r7 (by linarith) (by linarith)
  have u2 : s * mo m l 0 (-1 / 2) ≤ Real.sqrt K := by
    rw [hs]; exact us hm hml hl1 hN hK hε r7 (by linarith) (by linarith)
  have hM0 : 0 ≤ mo m l 1 (-1) := mo_nonneg hm hl _ _
  have hLL : L ≤ L ^ 2 := by nlinarith
  -- T1
  have T1 : 8 * κ ^ 2 * L * dz * s * mo m l 1 (-1) ≤ 8 * κ ^ 2 * cz * Real.sqrt K * (L ^ 2 * X) := by
    have p : mo m l (ρz / 2) 0 * mo m l 1 (-1) = mo m l 1 (-1 / 2) * mo m l (ρz / 2) (-1 / 2) := by
      rw [mo_mul hm hl, mo_mul hm hl]; congr 1 <;> ring
    have a := mul_le_mul_of_nonneg_left hdz
      (by positivity : 0 ≤ 8 * κ ^ 2 * L * s * mo m l 1 (-1))
    have b : 8 * κ ^ 2 * L * s * mo m l 1 (-1) * (cz * L * (s * mo m l (ρz / 2) 0)) =
        8 * κ ^ 2 * cz * (L ^ 2 * X) * (s * mo m l (ρz / 2) (-1 / 2)) := by
      rw [hX, show 8 * κ ^ 2 * L * s * mo m l 1 (-1) * (cz * L * (s * mo m l (ρz / 2) 0)) =
        8 * κ ^ 2 * cz * L ^ 2 * s * s * (mo m l (ρz / 2) 0 * mo m l 1 (-1)) by ring, p]; ring
    have c := mul_le_mul_of_nonneg_left u1 (by positivity : 0 ≤ 8 * κ ^ 2 * cz * (L ^ 2 * X))
    linarith [show 8 * κ ^ 2 * L * dz * s * mo m l 1 (-1) = 8 * κ ^ 2 * L * s * mo m l 1 (-1) * dz by ring]
  have T2 : 64 * L ^ 2 * κ ^ 2 * s * s * mo m l 1 (-1) ≤ 64 * κ ^ 2 * Real.sqrt K * (L ^ 2 * X) := by
    have p : mo m l 1 (-1) = mo m l 1 (-1 / 2) * mo m l 0 (-1 / 2) := by
      rw [mo_mul hm hl]; congr 1 <;> ring
    have b : 64 * L ^ 2 * κ ^ 2 * s * s * mo m l 1 (-1) =
        64 * κ ^ 2 * (L ^ 2 * X) * (s * mo m l 0 (-1 / 2)) := by rw [p, hX]; ring
    have c := mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ 64 * κ ^ 2 * (L ^ 2 * X))
    linarith
  have T3 : 4 * L * κz ^ 2 * κx * s * mo m l 1 (-1 / 2) ≤ 4 * κz ^ 2 * κx * (L ^ 2 * X) := by
    have := mul_le_mul_of_nonneg_left hLL (by positivity : 0 ≤ 4 * κz ^ 2 * κx * X)
    rw [hX] at this ⊢; linarith
  have T4 : 4 * L * κ * s * mo m l (1 / 2) (-1 / 2) ≤ 4 * κ * (L ^ 2 * X) := by
    have h := mo_le hm hml hl1 (a := 1 / 2) (a' := 1) (b := -1 / 2) (b' := -1 / 2)
      (by norm_num) (by norm_num)
    have := mul_le_mul hLL (mul_le_mul_of_nonneg_left h hs0)
      (mul_nonneg hs0 (mo_nonneg hm hl _ _)) (by positivity)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * κ)
    rw [hX]; linarith
  have T5 : 8 * L * κ * κx * s * mo m l (1 / 2) (-1) ≤ 8 * κ * κx * (L ^ 2 * X) := by
    have h := mo_le hm hml hl1 (a := 1 / 2) (a' := 1) (b := -1) (b' := -1 / 2)
      (by norm_num) (by norm_num)
    have := mul_le_mul hLL (mul_le_mul_of_nonneg_left h hs0)
      (mul_nonneg hs0 (mo_nonneg hm hl _ _)) (by positivity)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 8 * κ * κx)
    rw [hX]; linarith
  rw [← hX]
  linarith

include hm hml hl1 in
/-- The almost-sure bound on `‖U‖` in monomial form. -/
lemma uA_le {κx κz σ b Kb α : ℝ} (hκx : 0 ≤ κx) (hκz : 0 ≤ κz) (hσ : 0 ≤ σ) (hb0 : 0 ≤ b)
    (hKb : 0 ≤ Kb) (hb : b ≤ Kb * mo m l 0 α) :
    (3 * κx * κz * b + 2 * κz ^ 2 * (κx * b / Real.sqrt m) + σ * κz) /
        (2 * Real.sqrt (l * m)) + κx * κz * (κx * b / Real.sqrt m) / l ≤
      ((3 / 2) * κx * κz * Kb + κz ^ 2 * κx * Kb + σ * κz / 2 + κx ^ 2 * κz * Kb) *
        (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2)) := by
  have hl : 0 < l := hm.trans_le hml
  have e : (3 * κx * κz * b + 2 * κz ^ 2 * (κx * b / Real.sqrt m) + σ * κz) /
        (2 * Real.sqrt (l * m)) + κx * κz * (κx * b / Real.sqrt m) / l =
      (3 / 2) * κx * κz * (b * (mo m l (1 / 2) 0 * mo m l 0 (-1 / 2))) +
        κz ^ 2 * κx * (b * (mo m l (1 / 2) 0 * mo m l (1 / 2) 0 * mo m l 0 (-1 / 2))) +
        σ * κz / 2 * (mo m l (1 / 2) 0 * mo m l 0 (-1 / 2)) +
        κx ^ 2 * κz * (b * (mo m l (1 / 2) 0 * mo m l 0 (-1))) := by
    rw [Real.sqrt_mul hl.le, ← inv_l' (m := m), ← inv_sl' hl, ← inv_sm' hm]
    ring
  rw [e]
  have c1 : mo m l (1 / 2) 0 * mo m l 0 (-1 / 2) = mo m l (1 / 2) (-1 / 2) := by
    rw [mo_mul hm hl]; congr 1 <;> ring
  have c2 : mo m l (1 / 2) 0 * mo m l (1 / 2) 0 * mo m l 0 (-1 / 2) = mo m l 1 (-1 / 2) := by
    rw [mo_mul hm hl, mo_mul hm hl]; congr 1 <;> ring
  have c3 : mo m l (1 / 2) 0 * mo m l 0 (-1) = mo m l (1 / 2) (-1) := by
    rw [mo_mul hm hl]; congr 1 <;> ring
  rw [c1, c2, c3]
  have bnd : ∀ a b' : ℝ, b * mo m l a b' ≤ Kb * mo m l a (α + b') := by
    intro a b'
    calc b * mo m l a b' ≤ Kb * mo m l 0 α * mo m l a b' :=
          mul_le_mul_of_nonneg_right hb (mo_nonneg hm hl _ _)
      _ = Kb * mo m l a (α + b') := by rw [mul_assoc, mo_mul hm hl]; congr 2; ring
  have k1 : mo m l (1 / 2) (α + -1 / 2) ≤ mo m l 1 (α - 1 / 2) :=
    mo_le hm hml hl1 (by norm_num) (by linarith)
  have k2 : mo m l 1 (α + -1 / 2) = mo m l 1 (α - 1 / 2) := by congr 1; ring
  have k3 : mo m l (1 / 2) (α + -1) ≤ mo m l 1 (α - 1 / 2) :=
    mo_le hm hml hl1 (by norm_num) (by linarith)
  have b1 := (bnd (1 / 2) (-1 / 2)).trans (mul_le_mul_of_nonneg_left k1 hKb)
  have b2 := bnd 1 (-1 / 2)
  rw [k2] at b2
  have b3 := (bnd (1 / 2) (-1)).trans (mul_le_mul_of_nonneg_left k3 hKb)
  have hA0 := mo_nonneg hm hl (1 / 2) (-1 / 2)
  have hB0 := mo_nonneg hm hl 1 (α - 1 / 2)
  nlinarith [mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ (3 / 2) * κx * κz),
    mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ κz ^ 2 * κx),
    mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ κx ^ 2 * κz),
    mul_nonneg (by positivity : 0 ≤ σ * κz / 2) hB0,
    mul_nonneg (by positivity : 0 ≤ (3 / 2) * κx * κz * Kb) hA0,
    mul_nonneg (by positivity : 0 ≤ κz ^ 2 * κx * Kb) hA0,
    mul_nonneg (by positivity : 0 ≤ κx ^ 2 * κz * Kb) hA0]

end Atoms3

end UniformKIV.FBA


namespace UniformKIV.FBA

open UniformKIV UniformKIV.D1

section Meas

variable {Hx Hz : Type*}
  [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx] [MeasurableSpace Hx]
  [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz] [MeasurableSpace Hz]

/-- The model with identity feature maps; the estimator of any model factors through it. -/
noncomputable def idModel : KIVModel Hz Hx Hx Hz := ⟨id, id, 0, 0⟩

variable (n : ℕ)

lemma Sz_pos' (w : Fin n → Hz × Hx × ℝ) (a : Hz) :
    0 ≤ ⟪SzHat (idModel (Hx := Hx) (Hz := Hz)) n w a, a⟫_ℝ := by
  have : ⟪SzHat (idModel (Hx := Hx) (Hz := Hz)) n w a, a⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i, ⟪(w i).1, a⟫_ℝ * ⟪(w i).1, a⟫_ℝ := by
    simp [SzHat, Szi, outer, idModel, sum_inner, inner_smul_left, real_inner_comm]
  rw [this]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

lemma inverse_pos' (A : Hz →L[ℝ] Hz) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {c : ℝ} (hc : 0 < c)
    (a : Hz) : 0 ≤ ⟪Ring.inverse (A + c • (1 : Hz →L[ℝ] Hz)) a, a⟫_ℝ := by
  have hu := UniformKIV.D1.isUnit_add_smul A hpos hc
  have ha : (A + c • (1 : Hz →L[ℝ] Hz)) (Ring.inverse (A + c • (1 : Hz →L[ℝ] Hz)) a) = a := by
    have : (A + c • (1 : Hz →L[ℝ] Hz)) * Ring.inverse (A + c • (1 : Hz →L[ℝ] Hz)) = 1 :=
      Ring.mul_inverse_cancel _ hu
    simpa using congrArg (fun F : Hz →L[ℝ] Hz => F a) this
  obtain ⟨a', ha'⟩ : ∃ a', a' = Ring.inverse (A + c • (1 : Hz →L[ℝ] Hz)) a := ⟨_, rfl⟩
  rw [← ha']
  rw [← ha'] at ha
  conv_rhs => rw [← ha]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right]
  have h1 := hpos a'
  rw [real_inner_comm] at h1
  have h2 : 0 ≤ ⟪a', a'⟫_ℝ := real_inner_self_nonneg
  positivity

lemma inverse_continuousAt' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hu : IsUnit A) :
    ContinuousAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) A := by
  obtain ⟨u, rfl⟩ := hu
  exact NormedRing.inverse_continuousAt u

lemma cont_SzHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => SzHat (idModel (Hx := Hx) (Hz := Hz)) n w) := by
  unfold SzHat Szi outer idModel; fun_prop

lemma cont_SHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => SHat (idModel (Hx := Hx) (Hz := Hz)) n w) := by
  unfold SHat Si outer idModel; fun_prop

lemma cont_EnYphi :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => EnYphi (idModel (Hx := Hx) (Hz := Hz)) n w) := by
  unfold EnYphi idModel; fun_prop

lemma cont_SHatStar :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => SHatStar (idModel (Hx := Hx) (Hz := Hz)) n w) := by
  unfold SHatStar
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Hx) (F := Hz)).continuous.comp
    (cont_SHat n)

variable {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
include hμ

lemma cont_RzHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => RzHat (idModel (Hx := Hx) (Hz := Hz)) n w μ) := by
  unfold RzHat
  refine continuous_iff_continuousAt.2 fun w => ?_
  exact ContinuousAt.comp (g := Ring.inverse)
    (inverse_continuousAt' (UniformKIV.D1.isUnit_add_smul _ (Sz_pos' n w) hμ))
    (((cont_SzHat n).add continuous_const).continuousAt)

lemma Tmu_pos' (w : Fin n → Hz × Hx × ℝ) (a : Hx) :
    0 ≤ ⟪TmuHat (idModel (Hx := Hx) (Hz := Hz)) n w μ a, a⟫_ℝ := by
  simp only [TmuHat, SHatStar, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]
  exact inverse_pos' _ (Sz_pos' n w) hμ _

lemma cont_TmuHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => TmuHat (idModel (Hx := Hx) (Hz := Hz)) n w μ) := by
  unfold TmuHat
  exact (cont_SHatStar n).clm_comp ((cont_RzHat n hμ).clm_comp (cont_SHat n))

include hlam

lemma cont_TmlHatInv :
    Continuous (fun w : Fin n → Hz × Hx × ℝ =>
      TmlHatInv (idModel (Hx := Hx) (Hz := Hz)) n w μ lam) := by
  unfold TmlHatInv
  refine continuous_iff_continuousAt.2 fun w => ?_
  exact ContinuousAt.comp (g := Ring.inverse)
    (inverse_continuousAt' (UniformKIV.D1.isUnit_add_smul _ (Tmu_pos' n hμ w) hlam))
    (((cont_TmuHat n hμ).add continuous_const).continuousAt)

lemma cont_hHat :
    Continuous (fun w : Fin n → Hz × Hx × ℝ => hHat (idModel (Hx := Hx) (Hz := Hz)) n w μ lam) := by
  unfold hHat
  exact (cont_TmlHatInv n hμ hlam).clm_apply ((cont_SHatStar n).clm_apply
    ((cont_RzHat n hμ).clm_apply (cont_EnYphi n)))

lemma cont_residHat (i : Fin n) :
    Continuous (fun w : Fin n → Hz × Hx × ℝ =>
      residHat (idModel (Hx := Hx) (Hz := Hz)) n w μ lam i) := by
  unfold residHat
  have h := cont_hHat (Hx := Hx) (Hz := Hz) n hμ hlam
  have h2 : Continuous fun w : Fin n → Hz × Hx × ℝ => (idModel (Hx := Hx) (Hz := Hz)).ψ (w i).2.1 := by
    unfold idModel; fun_prop
  exact (continuous_snd.comp (continuous_snd.comp (continuous_apply i))).sub (h.inner h2)

lemma cont_EnResPhi :
    Continuous (fun w : Fin n → Hz × Hx × ℝ =>
      EnResPhi (idModel (Hx := Hx) (Hz := Hz)) n w μ lam) := by
  unfold EnResPhi
  refine continuous_const.smul (continuous_finset_sum _ fun i _ => ?_)
  have h2 : Continuous fun w : Fin n → Hz × Hx × ℝ => (idModel (Hx := Hx) (Hz := Hz)).ϕ (w i).1 := by
    unfold idModel; fun_prop
  exact (cont_residHat n hμ hlam i).smul h2

lemma cont_Vhat (i : Fin n) :
    Continuous (fun w : Fin n → Hz × Hx × ℝ =>
      Vhat (idModel (Hx := Hx) (Hz := Hz)) n w μ lam i) := by
  unfold Vhat
  have hϕ : Continuous fun w : Fin n → Hz × Hx × ℝ => (idModel (Hx := Hx) (Hz := Hz)).ϕ (w i).1 := by
    unfold idModel; fun_prop
  have hψ : Continuous fun w : Fin n → Hz × Hx × ℝ => (idModel (Hx := Hx) (Hz := Hz)).ψ (w i).2.1 := by
    unfold idModel; fun_prop
  have hSzi : Continuous fun w : Fin n → Hz × Hx × ℝ =>
      Szi (idModel (Hx := Hx) (Hz := Hz)) (w i) := by
    unfold Szi outer idModel; fun_prop
  have hout : Continuous fun w : Fin n → Hz × Hx × ℝ =>
      outer ((idModel (Hx := Hx) (Hz := Hz)).ψ (w i).2.1) ((idModel (Hx := Hx) (Hz := Hz)).ϕ (w i).1) := by
    unfold outer idModel; fun_prop
  have hR := cont_RzHat (Hx := Hx) (Hz := Hz) n hμ
  have hE := cont_EnResPhi (Hx := Hx) (Hz := Hz) n hμ hlam
  refine (cont_TmlHatInv n hμ hlam).clm_apply ?_
  refine (((cont_SHatStar n).clm_apply (hR.clm_apply
    ((cont_residHat n hμ hlam i).smul hϕ))).add (hout.clm_apply (hR.clm_apply hE))).sub ?_
  exact (cont_SHatStar n).clm_apply (hR.clm_apply (hSzi.clm_apply (hR.clm_apply hE)))

end Meas

section MeasModel

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]

lemma feat_meas (M : KIVModel 𝒵 𝒳 Hx Hz) (hψ : Measurable M.ψ) (hϕ : Measurable M.ϕ) (n : ℕ) :
    Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ =>
      fun i => (M.ϕ (D i).1, M.ψ (D i).2.1, (D i).2.2)) := by
  refine measurable_pi_lambda _ fun i => ?_
  have hi : Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ => D i) := measurable_pi_apply i
  exact (hϕ.comp (measurable_fst.comp hi)).prodMk
    ((hψ.comp (measurable_fst.comp (measurable_snd.comp hi))).prodMk
      (measurable_snd.comp (measurable_snd.comp hi)))

lemma Vhat_meas (M : KIVModel 𝒵 𝒳 Hx Hz) (hψ : Measurable M.ψ) (hϕ : Measurable M.ϕ) (n : ℕ)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (i : Fin n) :
    Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ => Vhat M n D μ lam i) := by
  have e : (fun D : Fin n → 𝒵 × 𝒳 × ℝ => Vhat M n D μ lam i) =
      (fun w : Fin n → Hz × Hx × ℝ => Vhat (idModel (Hx := Hx) (Hz := Hz)) n w μ lam i) ∘
        (fun D : Fin n → 𝒵 × 𝒳 × ℝ => fun i => (M.ϕ (D i).1, M.ψ (D i).2.1, (D i).2.2)) := by
    funext D; rfl
  rw [e]
  exact (cont_Vhat (Hx := Hx) (Hz := Hz) n hμ hlam i).measurable.comp (feat_meas M hψ hϕ n)

lemma Vpop_meas (M : KIVModel 𝒵 𝒳 Hx Hz) (hψ : Measurable M.ψ) (hϕ : Measurable M.ϕ) (n : ℕ)
    (μ lam : ℝ) (i : Fin n) :
    Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ => Vpop M n D μ lam i) := by
  have hc : Continuous (fun w : Hz × Hx × ℝ =>
      TmlInv M μ lam
        (Sstar M (Rz M μ ((w.2.2 - ⟪hml M μ lam, w.2.1⟫_ℝ) • w.1)) +
          outer w.2.1 w.1 (Rz M μ (S M (M.h0 - hml M μ lam))) -
          Sstar M (Rz M μ (outer w.1 w.1 (Rz M μ (S M (M.h0 - hml M μ lam))))))) := by
    unfold outer; fun_prop
  have hfi : Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ => (M.ϕ (D i).1, M.ψ (D i).2.1, (D i).2.2)) :=
    (measurable_pi_apply i).comp (feat_meas M hψ hϕ n)
  have e : (fun D : Fin n → 𝒵 × 𝒳 × ℝ => Vpop M n D μ lam i) =
      (fun w : Hz × Hx × ℝ =>
      TmlInv M μ lam
        (Sstar M (Rz M μ ((w.2.2 - ⟪hml M μ lam, w.2.1⟫_ℝ) • w.1)) +
          outer w.2.1 w.1 (Rz M μ (S M (M.h0 - hml M μ lam))) -
          Sstar M (Rz M μ (outer w.1 w.1 (Rz M μ (S M (M.h0 - hml M μ lam))))))) ∘
        (fun D : Fin n → 𝒵 × 𝒳 × ℝ => (M.ϕ (D i).1, M.ψ (D i).2.1, (D i).2.2)) := by
    funext D; rfl
  rw [e]
  exact hc.measurable.comp hfi

lemma diff_meas (M : KIVModel 𝒵 𝒳 Hx Hz) (hψ : Measurable M.ψ) (hϕ : Measurable M.ϕ) (n : ℕ)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    Measurable (fun p : (Fin n → 𝒵 × 𝒳 × ℝ) × (Fin n → Fin n → ℝ) =>
      ‖bootB M n p.1 μ lam p.2 - ZB M n p.1 μ lam p.2‖) := by
  unfold bootB ZB
  refine (((measurable_const.smul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_)).sub (measurable_const.smul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)))).norm
  · have hh : Measurable fun p : (Fin n → 𝒵 × 𝒳 × ℝ) × (Fin n → Fin n → ℝ) => p.2 i j / Real.sqrt 2 := by
      fun_prop
    exact hh.smul (((Vhat_meas M hψ hϕ n hμ hlam i).comp measurable_fst).sub
        ((Vhat_meas M hψ hϕ n hμ hlam j).comp measurable_fst))
  · have hh : Measurable fun p : (Fin n → 𝒵 × 𝒳 × ℝ) × (Fin n → Fin n → ℝ) => p.2 i j / Real.sqrt 2 := by
      fun_prop
    exact hh.smul (((Vpop_meas M hψ hϕ n μ lam i).comp measurable_fst).sub
        ((Vpop_meas M hψ hϕ n μ lam j).comp measurable_fst))

end MeasModel

end UniformKIV.FBA
namespace UniformKIV.PT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Greedy Ky Fan step: partial sums of Courant–Fischer eigenvalues of a positive operator are
dominated, up to `δ`, by the quadratic form summed over an orthonormal finite set. -/
lemma greedy (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) :
    ∀ N : ℕ, ∀ δ > (0 : ℝ), ∃ s : Finset E, Orthonormal ℝ (Subtype.val : ↥(s : Set E) → E) ∧
      s.card ≤ N ∧
      ∑ i ∈ Finset.range N, eigenvalue A (i + 1) ≤ ∑ v ∈ s, ⟪v, A v⟫_ℝ + δ := by
  classical
  have hsup0 : ∀ V : Submodule ℝ E,
      0 ≤ ⨆ x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ :=
    fun V => Real.iSup_nonneg fun x => hpos _
  intro N
  induction N with
  | zero =>
    intro δ hδ
    refine ⟨∅, ?_, by simp, ?_⟩
    · rw [orthonormal_subtype_iff_ite]; simp
    · simp; exact hδ.le
  | succ N ih =>
    intro δ hδ
    obtain ⟨s, hs, hcard, hsum⟩ := ih (δ / 2) (by positivity)
    set V : Submodule ℝ E := Submodule.span ℝ (s : Set E) with hV
    have hfr : Module.finrank ℝ V + 1 ≤ N + 1 := by
      have := finrank_span_finset_le_card (R := ℝ) s
      have : Module.finrank ℝ V ≤ s.card := this
      omega
    have hfd : FiniteDimensional ℝ V := FiniteDimensional.span_finset ℝ s
    set S := ⨆ x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ with hS
    have hνS : eigenvalue A (N + 1) ≤ S := by
      unfold eigenvalue
      refine ciInf_le ⟨0, ?_⟩ (⟨V, hfd, hfr⟩ :
        {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ N + 1})
      rintro _ ⟨W, rfl⟩
      exact hsup0 W.1
    rw [Finset.sum_range_succ]
    rcases isEmpty_or_nonempty {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} with he | hne
    · have hS0 : S ≤ 0 := Real.iSup_nonpos fun x => (he.false x).elim
      refine ⟨s, hs, by omega, ?_⟩
      linarith
    · have hbdd : BddAbove (Set.range fun x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} =>
          ⟪(x : E), A x⟫_ℝ) := by
        refine ⟨‖A‖, ?_⟩
        rintro _ ⟨x, rfl⟩
        calc ⟪(x : E), A x⟫_ℝ ≤ ‖(x : E)‖ * ‖A x‖ := real_inner_le_norm _ _
          _ ≤ ‖(x : E)‖ * (‖A‖ * ‖(x : E)‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
          _ = ‖A‖ := by rw [x.2.2]; ring
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show S - δ / 2 < S by linarith)
      have hxV : (x : E) ∈ Vᗮ := x.2.1
      have hx1 : ‖(x : E)‖ = 1 := x.2.2
      have horth : ∀ w ∈ s, ⟪w, (x : E)⟫_ℝ = 0 := fun w hw =>
        (Submodule.mem_orthogonal V _).1 hxV w (Submodule.subset_span hw)
      have hxs : (x : E) ∉ s := by
        intro hmem
        have := horth _ hmem
        rw [real_inner_self_eq_norm_sq, hx1] at this
        norm_num at this
      refine ⟨insert (x : E) s, ?_, ?_, ?_⟩
      · rw [orthonormal_subtype_iff_ite] at hs ⊢
        intro v hv w hw
        rw [Finset.coe_insert] at hv hw
        rcases hv with rfl | hv <;> rcases hw with rfl | hw
        · simp [real_inner_self_eq_norm_sq, hx1]
        · have hne : (x : E) ≠ w := fun h => hxs (h ▸ hw)
          rw [if_neg hne, real_inner_comm]; exact horth w hw
        · have hne : v ≠ (x : E) := fun h => hxs (h ▸ hv)
          rw [if_neg hne]; exact horth v hv
        · exact hs v hv w hw
      · rw [Finset.card_insert_of_notMem hxs]; omega
      · rw [Finset.sum_insert hxs]
        linarith

end UniformKIV.PT

namespace UniformKIV.FBA

open UniformKIV UniformKIV.D1

section Bounds

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ : ℝ} (hμ : 0 < μ)
include hM hμ

/-- `0 ≤ ⟪x, R S_z x⟫ ≤ µ^{-1} ⟪x, S_z x⟫`. -/
lemma RzSz_quad (x : Hz) :
    0 ≤ ⟪x, (Rz M μ ∘L Sz M) x⟫_ℝ ∧ μ * ⟪x, (Rz M μ ∘L Sz M) x⟫_ℝ ≤ ⟪x, Sz M x⟫_ℝ := by
  obtain ⟨w, hw⟩ : ∃ w, w = Rz M μ x := ⟨_, rfl⟩
  have hx : x = Sz M w + μ • w := by
    rw [hw, Sz_Rz M hM hμ]; abel
  have hq : ⟪x, (Rz M μ ∘L Sz M) x⟫_ℝ = ⟪Sz M w, Sz M w⟫_ℝ + μ * ⟪w, Sz M w⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ← Rz_sym M hM hμ, ← hw]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, inner_add_right, inner_smul_right, ← Sz_sym M hM]
  have hS : ⟪x, Sz M x⟫_ℝ = ⟪Sz M w, Sz M (Sz M w)⟫_ℝ + 2 * μ * ⟪Sz M w, Sz M w⟫_ℝ +
      μ ^ 2 * ⟪w, Sz M w⟫_ℝ := by
    rw [hx]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [← Sz_sym M hM w (Sz M w)]
    ring
  have h1 : 0 ≤ ⟪Sz M w, Sz M w⟫_ℝ := real_inner_self_nonneg
  have h2 : 0 ≤ ⟪w, Sz M w⟫_ℝ := by rw [← Sz_sym M hM]; exact Sz_pos M hM w
  have h3 : 0 ≤ ⟪Sz M w, Sz M (Sz M w)⟫_ℝ := by
    rw [← Sz_sym M hM]; exact Sz_pos M hM _
  refine ⟨by rw [hq]; positivity, ?_⟩
  rw [hq, hS]
  nlinarith [mul_nonneg hμ.le h1]

/-- `tr(S_z (S_z+µ)^{-1}) ≤ κz² / µ`. -/
lemma trz1_le : trz1 M μ ≤ κz ^ 2 / μ := by
  classical
  haveI := hM.1
  obtain ⟨A, hA⟩ : ∃ A : Hz →L[ℝ] Hz, A = Rz M μ ∘L Sz M := ⟨_, rfl⟩
  have hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ := fun x => by rw [hA]; exact (RzSz_quad M hM hμ x).1
  have hbessel : ∀ s : Finset Hz, Orthonormal ℝ (Subtype.val : ↥(s : Set Hz) → Hz) →
      ∑ v ∈ s, ⟪v, A v⟫_ℝ ≤ κz ^ 2 / μ := by
    intro s hs
    have hint : ∀ v : Hz, Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪v, M.ϕ o.1⟫_ℝ ^ 2) M.P := by
      intro v
      refine Integrable.of_bound (((phi_aesm M hM).const_inner).pow 2) (‖v‖ ^ 2 * κz ^ 2)
        (Filter.Eventually.of_forall fun o => ?_)
      rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _) (norm_nonneg _))) 2
    have hSq : ∀ v : Hz, ⟪v, Sz M v⟫_ℝ = ∫ o, ⟪v, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P := by
      intro v; rw [inner_Sz M hM]; congr 1; funext o; rw [real_inner_comm (M.ϕ o.1) v, sq]
    have hsum : ∑ v ∈ s, ⟪v, Sz M v⟫_ℝ ≤ κz ^ 2 := by
      simp_rw [hSq]
      rw [← integral_finset_sum s fun v _ => hint v]
      calc ∫ o, ∑ v ∈ s, ⟪v, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P ≤ ∫ _o, κz ^ 2 ∂M.P := by
            refine integral_mono (integrable_finset_sum s fun v _ => hint v)
              (integrable_const _) fun o => ?_
            have hb := hs.sum_inner_products_le (x := M.ϕ o.1) (s := Finset.univ)
            have e : ∑ v ∈ s, ⟪v, M.ϕ o.1⟫_ℝ ^ 2 =
                ∑ i : (s : Set Hz), ‖⟪(i : Hz), M.ϕ o.1⟫_ℝ‖ ^ 2 := by
              rw [← Finset.sum_coe_sort s]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Real.norm_eq_abs, sq_abs]
            simp only
            rw [e]
            exact hb.trans (pow_le_pow_left₀ (norm_nonneg _) (hM.2.2.2.2.2.2.2.1 _) 2)
        _ = κz ^ 2 := by simp
    have hle : ∀ v ∈ s, ⟪v, A v⟫_ℝ ≤ μ⁻¹ * ⟪v, Sz M v⟫_ℝ := by
      intro v _
      have h := (RzSz_quad M hM hμ v).2
      rw [← hA] at h
      rw [inv_mul_eq_div, le_div_iff₀ hμ]
      linarith
    calc ∑ v ∈ s, ⟪v, A v⟫_ℝ ≤ ∑ v ∈ s, μ⁻¹ * ⟪v, Sz M v⟫_ℝ := Finset.sum_le_sum hle
      _ = μ⁻¹ * ∑ v ∈ s, ⟪v, Sz M v⟫_ℝ := by rw [Finset.mul_sum]
      _ ≤ μ⁻¹ * κz ^ 2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hμ.le)
      _ = κz ^ 2 / μ := by rw [inv_mul_eq_div]
  have hν0 : ∀ s, 0 ≤ eigenvalue A s := fun s =>
    Real.iInf_nonneg fun V => Real.iSup_nonneg fun x => hpos _
  have hK : 0 ≤ κz ^ 2 / μ := by positivity
  unfold trz1 posTrace localWidthSq
  rw [← hA]
  refine Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> simp [hν0]) fun n => ?_
  cases n with
  | zero => simpa using hK
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, if_false, add_zero, Nat.succ_pos, if_true]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨s, hs, -, hsum⟩ := UniformKIV.PT.greedy A (fun x => hpos x) m δ hδ
    have := hbessel s hs
    linarith

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

/-- Explicit sup-norm bound on the influence function `U`. -/
lemma U_bound (o : 𝒵 × 𝒳 × ℝ) (hres : |resid M o| ≤ σbar) :
    ‖U M μ lam o‖ ≤ (3 * κx * κz * biasNorm M μ lam +
        2 * κz ^ 2 * (κx * biasNorm M μ lam / Real.sqrt μ) + σbar * κz) /
        (2 * Real.sqrt (lam * μ)) + κx * κz * (κx * biasNorm M μ lam / Real.sqrt μ) / lam := by
  have h := U_norm_le M hM hμ hlam o hres
  obtain ⟨d, hd⟩ : ∃ d, d = M.h0 - hml M μ lam := ⟨_, rfl⟩
  rw [← hd] at h
  have hb : biasNorm M μ lam = ‖d‖ := by rw [hd]; rfl
  have hp : ‖Rz M μ (S M d)‖ ≤ κx * ‖d‖ / Real.sqrt μ := by
    have h1 := Rz_norm_sq M hM hμ (S M d)
    have h2 := proj_bias_le M hM hμ d
    rw [Rz_sym M hM hμ, real_inner_comm] at h1
    have h3 : μ * ‖Rz M μ (S M d)‖ ^ 2 ≤ (κx * ‖d‖) ^ 2 := by
      rw [mul_pow]
      rw [Rz_sym M hM hμ] at h1
      linarith
    have hsμ := Real.sqrt_pos.2 hμ
    rw [le_div_iff₀ hsμ]
    have h4 : (‖Rz M μ (S M d)‖ * Real.sqrt μ) ^ 2 ≤ (κx * ‖d‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hμ.le]; linarith
    have hκ : 0 ≤ κx * ‖d‖ := mul_nonneg hM.2.2.2.1.le (norm_nonneg _)
    exact (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) hsμ.le) hκ two_ne_zero).1 h4
  rw [hb]
  have hκx := hM.2.2.2.1
  have hκz := hM.2.2.2.2.1
  have hD : 0 < 2 * Real.sqrt (lam * μ) := by positivity
  refine h.trans (add_le_add ?_ ?_)
  · refine div_le_div_of_nonneg_right ?_ hD.le
    have := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2 * κz ^ 2)
    linarith
  · refine div_le_div_of_nonneg_right ?_ hlam.le
    exact mul_le_mul_of_nonneg_left hp (by positivity)

end Bounds

section Bern

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]

/-- Bernstein bound for the empirical mean of the influence function. -/
lemma meanU_tail (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : ∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ a) (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η ≤ 1) :
    (sampleLaw M n {D | (3 * a * Real.sqrt (Real.log (2 / η)) + 4 * a * Real.log (2 / η)) /
        Real.sqrt n < ‖(n : ℝ)⁻¹ • ∑ i, U M μ lam (D i)‖}).toReal ≤ η := by
  haveI := hM.1
  haveI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  have hUm : Measurable (U M μ lam) := U_meas M hM hμ hlam
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure Hx, ρ = M.P.map (U M μ lam) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure ρ := by rw [hρ]; exact Measure.isProbabilityMeasure_map hUm.aemeasurable
  have hρa : ∀ᵐ x ∂ρ, ‖x‖ ≤ a := by
    rw [hρ]; exact (ae_map_iff hUm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2 ha
  have hmean : ∫ x, x ∂ρ = 0 := by
    rw [hρ, integral_map (f := fun x : Hx => x) hUm.aemeasurable aestronglyMeasurable_id]
    exact U_mean M hM hμ hlam
  have hvar : ∫ x, ‖x‖ ^ 2 ∂ρ ≤ a ^ 2 := by
    calc ∫ x, ‖x‖ ^ 2 ∂ρ ≤ ∫ _x, a ^ 2 ∂ρ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            (integrable_const _) ?_
          filter_upwards [hρa] with x hx
          exact pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = a ^ 2 := by simp
  have hB := bounded_bernstein_tail ρ a a ha0 hρa hmean hvar n hn η hη0 hη1
  have hpi : Measure.pi (fun _ : Fin n => ρ) =
      (sampleLaw M n).map (fun D : Fin n → 𝒵 × 𝒳 × ℝ => fun i => U M μ lam (D i)) := by
    rw [hρ, sampleLaw]
    exact (Measure.pi_map_pi (fun _ => hUm.aemeasurable)).symm
  have hFm : Measurable (fun D : Fin n → 𝒵 × 𝒳 × ℝ => fun i => U M μ lam (D i)) :=
    measurable_pi_lambda _ fun i => hUm.comp (measurable_pi_apply i)
  have hS : MeasurableSet {u : Fin n → Hx | 3 * a * Real.sqrt (Real.log (2 / η)) +
      4 * a * Real.log (2 / η) / Real.sqrt n < ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [hpi, Measure.map_apply hFm hS] at hB
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun D hD => ?_)) hB
  simp only [Set.mem_setOf_eq, Set.mem_preimage] at hD ⊢
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hN
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hL : 0 ≤ Real.log (2 / η) :=
    Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have hc : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    have h := Real.mul_self_sqrt hN.le
    have hs : Real.sqrt (n : ℝ) ≠ 0 := hsn.ne'
    field_simp
    nth_rewrite 2 [← h]
    ring
  have e : ‖(Real.sqrt n)⁻¹ • ∑ i, U M μ lam (D i)‖ =
      Real.sqrt n * ‖(n : ℝ)⁻¹ • ∑ i, U M μ lam (D i)‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsn),
      abs_of_pos (inv_pos.2 hN), ← mul_assoc, hc]
  rw [e]
  rw [div_lt_iff₀ hsn] at hD
  have h4 : 4 * a * Real.log (2 / η) / Real.sqrt n ≤ 4 * a * Real.log (2 / η) :=
    div_le_self (by positivity) hsn1
  linarith only [hD, h4]

end Bern

end UniformKIV.FBA

namespace UniformKIV.FBA

lemma den_eq {m l : ℝ} (hm : 0 < m) (hl : 0 < l) (A B C Dt : ℝ) :
    A / l + B / (l * Real.sqrt m) + C / Real.sqrt (l * m) + Dt / (Real.sqrt l * m) =
      A * mo m l 0 (-1) + B * mo m l (1 / 2) (-1) + C * mo m l (1 / 2) (-1 / 2) +
        Dt * mo m l 1 (-1 / 2) := by
  rw [← inv_l (m := m) hl, ← inv_lsm hm hl, ← inv_slm hm hl, ← inv_slm' hm hl]; ring

lemma c60_le {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) : Real.sqrt (60 * (1 + 4 * d ^ 2)) ≤ 11 := by
  rw [Real.sqrt_le_left (by norm_num)]; nlinarith

section Markov

lemma markov_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (Q : Measure β) [IsProbabilityMeasure Q]
    {S : Set (α × β)} (hS : MeasurableSet S) {c t : ℝ}
    (hc : 0 < c) (ht : ((P.prod Q) S).toReal ≤ t) :
    (P {x | c < (Q (Prod.mk x ⁻¹' S)).toReal}).toReal ≤ t / c := by
  have hg : Measurable fun x => Q (Prod.mk x ⁻¹' S) := measurable_measure_prodMk_left hS
  have hsub : {x | c < (Q (Prod.mk x ⁻¹' S)).toReal} ⊆
      {x | ENNReal.ofReal c ≤ Q (Prod.mk x ⁻¹' S)} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hx.le
  have hm := meas_ge_le_lintegral_div (μ := P) hg.aemeasurable (ENNReal.ofReal_pos.2 hc).ne'
    ENNReal.ofReal_ne_top
  rw [← Measure.prod_apply hS] at hm
  have hfin : (P.prod Q) S ≠ ⊤ := measure_ne_top _ _
  calc (P {x | c < (Q (Prod.mk x ⁻¹' S)).toReal}).toReal
      ≤ (P {x | ENNReal.ofReal c ≤ Q (Prod.mk x ⁻¹' S)}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ((P.prod Q) S / ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono (ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.2 hc).ne') hm
    _ = ((P.prod Q) S).toReal / c := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hc.le]
    _ ≤ t / c := div_le_div_of_nonneg_right ht hc.le

end Markov

section Assemble

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]

set_option maxHeartbeats 1600000 in
/-- Theorem F.1's bound in rate form, given the atom bounds. -/
lemma boundF1_core (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (n : ℕ)
    (D : Fin n → 𝒵 × 𝒳 × ℝ) {m l η K ε ρx ρz α c VB : ℝ} (hm : 0 < m) (hml : m ≤ l)
    (hl1 : l ≤ 1) (hN : 1 ≤ (n : ℝ)) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hL : 1 ≤ lfun η) (hc : 1 ≤ c)
    (hρx1 : 1 ≤ ρx) (hρx2 : ρx ≤ 2) (hρz1 : 1 ≤ ρz) (hα0 : 0 ≤ α)
    (r4 : m ^ (-4 : ℝ) * l ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε))
    (r5 : m ^ (-(1 + 2 * ρz)) * l ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε))
    (r6 : m ^ (-(1 + ρz)) * l ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε))
    (r7 : m ^ (-3 : ℝ) * l ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε))
    (hκx0 : 0 ≤ κx) (hκz0 : 0 ≤ κz)
    (hCeta0 : 0 ≤ Ceta η) (hCeta : Ceta η ≤ 3 * lfun η)
    (hg10 : 0 ≤ gt1 κx κz n η) (hg20 : 0 ≤ gt2 κz σbar n η)
    (hdB0 : 0 ≤ 3 * deltaOp M κx κz n m l η) (hdz0 : 0 ≤ deltaZ M κz n m η)
    (hdPz0 : 0 ≤ deltaPz M κz n m η)
    (hb0 : 0 ≤ biasNorm M m l) (hv0 : 0 ≤ projBias M m l)
    (hDh0 : 0 ≤ DeltaH M n D m l) (hDhml0 : 0 ≤ DeltaHml M n D m l) (hVB0 : 0 ≤ VB)
    (hg1 : gt1 κx κz n η ≤ c * lfun η * (Real.sqrt n)⁻¹)
    (hg2 : gt2 κz σbar n η ≤ c * lfun η * (Real.sqrt n)⁻¹)
    (hdB2 : 3 * deltaOp M κx κz n m l η ≤ 1 / 2)
    (hdB : 3 * deltaOp M κx κz n m l η ≤ c * lfun η ^ 2 * ((Real.sqrt n)⁻¹ * mo m l 1 (-1 / 2)))
    (hdz : deltaZ M κz n m η ≤ c * lfun η * ((Real.sqrt n)⁻¹ * mo m l (ρz / 2) 0))
    (hdPz : deltaPz M κz n m η ≤ c * lfun η * ((Real.sqrt n)⁻¹ * mo m l (1 / 2) 0))
    (hq1 : Real.sqrt (deltaPmu M κz n m η) ≤ c * lfun η * mo m l (ρz / 2) 0)
    (hq2 : Real.sqrt (deltaPPmu M κx κz n m η) ≤ c * lfun η * mo m l (ρz / 2) 0)
    (hq3 : Real.sqrt (deltaPPPmu M κx κz n m η) ≤ c * lfun η * mo m l (ρz / 2) 0)
    (hq4 : Real.sqrt (deltaPPPPmu M κz n m η) ≤ c * lfun η * mo m l (1 / 2) 0)
    (hgp : Real.sqrt (gammaP κz σbar n η) ≤ c * lfun η)
    (hgpp : Real.sqrt (gammaPP M κz σbar n m η) ≤ c * lfun η * mo m l (ρz / 2) 0)
    (hb : biasNorm M m l ≤ c * mo m l 0 α) (hv : projBias M m l ≤ c * mo m l 0 α)
    (hDhml : DeltaHml M n D m l ≤ c * lfun η * ((Real.sqrt n)⁻¹ *
      (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2))) + VB)
    (hVB : l ^ (ρx / 2) * VB ≤ c * lfun η ^ 4 * (n : ℝ) ^ (-ε / 2) * (Real.sqrt n)⁻¹)
    (hDh : DeltaH M n D m l ≤ biasNorm M m l + DeltaHml M n D m l) :
    l ^ (ρx / 2) * boundF1 M κx κz σbar n D m l η ≤
      3 * lfun η * (200 * (1 + kap κx κz + kap κx κz * κx + κx * κz ^ 2) *
        (c ^ 5 * lfun η ^ 4 * (Real.sqrt K * (n : ℝ) ^ (-ε / 2)))) := by
  have hl : 0 < l := hm.trans_le hml
  have hκ0 : 0 ≤ kap κx κz := mul_nonneg hκx0 hκz0
  have hc60 := c60_le hdB0 hdB2
  have hcore := core_bound hm hml hl1 hN hε hK hL hc hρx1 hρx2 hρz1 hα0 r4 r5 r6 r7
    hg10 hg20 hdB0 hdz0 hdPz0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hb0 hv0 hDh0 hDhml0 hVB0
    hκ0 hκx0 hκz0 (Real.sqrt_nonneg _) hc60 hg1 hg2 hdB2 hdB hdz hdPz hq1 hq2 hq3 hq4 hgp hgpp
    hb hv hDhml hVB hDh
  have hZ0 : 0 ≤ 200 * (1 + kap κx κz + kap κx κz * κx + κx * κz ^ 2) *
      (c ^ 5 * lfun η ^ 4 * (Real.sqrt K * (n : ℝ) ^ (-ε / 2))) := by
    have := Wnn (K := K) (ε := ε) (N := (n : ℝ)) (m := m) hm hN hL hc
    positivity
  simp only [boundF1]
  rw [den_eq hm hl, mu_mhalf (l := l), sqrt_lm hm hl, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hcore hCeta0).trans (mul_le_mul_of_nonneg_right hCeta hZ0)

end Assemble

end UniformKIV.FBA

namespace UniformKIV.FBA

lemma L2_le {L N ε : ℝ} (hN : 1 ≤ N) (hL0 : 0 ≤ L) (hLle : L ≤ N ^ (ε / 16)) :
    L ^ 2 ≤ N ^ (ε / 8) := by
  have hN0 : 0 < N := by linarith
  calc L ^ 2 ≤ (N ^ (ε / 16)) ^ 2 := pow_le_pow_left₀ hL0 hLle 2
    _ = N ^ (ε / 8) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf

lemma small {x A L N K ε u : ℝ} (hN : 1 ≤ N) (hL1 : 1 ≤ L) (hLle : L ≤ N ^ (ε / 16))
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hx : x ≤ A * L ^ 2 * u) (hu : u ≤ Real.sqrt K * N ^ (-ε / 2))
    (hu0 : 0 ≤ u) (hev : 2 * (A * Real.sqrt K) ≤ N ^ (3 * ε / 8)) : x ≤ 1 / 2 := by
  have hN0 : 0 < N := by linarith
  have h1 := L2_le hN (by linarith) hLle
  have h2 : x ≤ A * Real.sqrt K * (N ^ (ε / 8) * N ^ (-ε / 2)) := by
    calc x ≤ A * L ^ 2 * u := hx
      _ ≤ A * N ^ (ε / 8) * (Real.sqrt K * N ^ (-ε / 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) hu hu0
          exact mul_nonneg hA (Real.rpow_nonneg hN0.le _)
      _ = _ := by ring
  have h3 : N ^ (ε / 8) * N ^ (-ε / 2) = N ^ (-(3 * ε / 8)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have h4 : N ^ (3 * ε / 8) * N ^ (-(3 * ε / 8)) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have h5 : 0 ≤ N ^ (-(3 * ε / 8)) := Real.rpow_nonneg hN0.le _
  rw [h3] at h2
  have := mul_le_mul_of_nonneg_right hev h5
  rw [h4] at this
  linarith only [h2, this]

lemma final2 {Bd l ρx L N ε c K Cκ mt cm : ℝ} (hN : 1 ≤ N) (hl : 0 < l) (hL0 : 0 ≤ L)
    (hLle : L ≤ N ^ (ε / 16)) (hcm : 0 < cm) (hε : 0 ≤ ε) (hX0 : 0 ≤ Cκ * c ^ 5 * Real.sqrt K)
    (h : l ^ (ρx / 2) * Bd ≤ 3 * L * (200 * Cκ * (c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)))))
    (hinv : l ^ (ρx / 2) * l ^ (-ρx / 2) = 1)
    (hq : l ^ (-ρx / 2) ≤ Real.sqrt mt / Real.sqrt cm) :
    Bd ≤ (600 * Cκ * c ^ 5 * Real.sqrt K / Real.sqrt cm + 1) * N ^ (-(ε / 8)) * Real.sqrt mt := by
  have hN0 : 0 < N := by linarith
  have hL5 : L ^ 5 ≤ N ^ (5 * ε / 16) := by
    calc L ^ 5 ≤ (N ^ (ε / 16)) ^ 5 := pow_le_pow_left₀ hL0 hLle 5
      _ = N ^ (5 * ε / 16) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have e1 : N ^ (5 * ε / 16) * N ^ (-ε / 2) = N ^ (-(3 * ε / 16)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have e2 : N ^ (-(3 * ε / 16)) ≤ N ^ (-(ε / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  set X := 600 * Cκ * c ^ 5 * Real.sqrt K with hX
  have hX0' : 0 ≤ X := by rw [hX]; linarith only [hX0]
  have hY : l ^ (ρx / 2) * Bd ≤ X * N ^ (-(ε / 8)) := by
    have hp : 0 ≤ N ^ (-ε / 2) := Real.rpow_nonneg hN0.le _
    calc l ^ (ρx / 2) * Bd ≤ 3 * L * (200 * Cκ * (c ^ 5 * L ^ 4 * (Real.sqrt K * N ^ (-ε / 2)))) := h
      _ = X * (L ^ 5 * N ^ (-ε / 2)) := by rw [hX]; ring
      _ ≤ X * (N ^ (5 * ε / 16) * N ^ (-ε / 2)) := by gcongr
      _ = X * N ^ (-(3 * ε / 16)) := by rw [e1]
      _ ≤ X * N ^ (-(ε / 8)) := mul_le_mul_of_nonneg_left e2 hX0'
  have hq0 : 0 ≤ l ^ (-ρx / 2) := Real.rpow_nonneg hl.le _
  have hZ0 : 0 ≤ X * N ^ (-(ε / 8)) := mul_nonneg hX0' (Real.rpow_nonneg hN0.le _)
  have hscm : 0 < Real.sqrt cm := Real.sqrt_pos.2 hcm
  calc Bd = l ^ (-ρx / 2) * (l ^ (ρx / 2) * Bd) := by
        rw [← mul_assoc, mul_comm (l ^ (-ρx / 2)), hinv, one_mul]
    _ ≤ l ^ (-ρx / 2) * (X * N ^ (-(ε / 8))) := mul_le_mul_of_nonneg_left hY hq0
    _ ≤ Real.sqrt mt / Real.sqrt cm * (X * N ^ (-(ε / 8))) := mul_le_mul_of_nonneg_right hq hZ0
    _ = X / Real.sqrt cm * N ^ (-(ε / 8)) * Real.sqrt mt := by ring
    _ ≤ (X / Real.sqrt cm + 1) * N ^ (-(ε / 8)) * Real.sqrt mt := by
        have : 0 ≤ N ^ (-(ε / 8)) * Real.sqrt mt :=
          mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.sqrt_nonneg _)
        linarith only [this]

lemma upc {x a b L u : ℝ} (h : x ≤ a * L * u) (hab : a ≤ b) (hL : 0 ≤ L) (hu : 0 ≤ u) :
    x ≤ b * L * u := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hL) hu)

lemma sqrtL_le {L : ℝ} (hL : 1 ≤ L) : Real.sqrt L ≤ L := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

section MeasB

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]

lemma boundF1_meas (M : KIVModel 𝒵 𝒳 Hx Hz) (hψ : Measurable M.ψ) (hϕ : Measurable M.ϕ)
    (κx κz σbar : ℝ) (n : ℕ) {m l : ℝ} (η : ℝ) (hm : 0 < m) (hl : 0 < l) :
    Measurable (fun D => boundF1 M κx κz σbar n D m l η) := by
  have h := hHat_measurable M hψ hϕ n m l hm hl
  have h1 : Measurable fun D => DeltaH M n D m l := by
    unfold DeltaH; exact (measurable_const.sub h).norm
  have h2 : Measurable fun D => DeltaHml M n D m l := by
    unfold DeltaHml; exact (measurable_const.sub h).norm
  simp only [boundF1]
  fun_prop

end MeasB

section NN

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]

lemma deltaZ_nn (M : KIVModel 𝒵 𝒳 Hx Hz) {κz μ η : ℝ} (n : ℕ) (hκz : 0 ≤ κz)
    (hL : 0 ≤ lfun η) (hm : 0 < μ) : 0 ≤ deltaZ M κz n μ η := by
  unfold deltaZ; positivity

lemma gt1_nn {κx κz η : ℝ} (n : ℕ) (hκx : 0 ≤ κx) (hκz : 0 ≤ κz) (hL : 0 ≤ lfun η) :
    0 ≤ gt1 κx κz n η := by
  have hk : 0 ≤ kap κx κz := mul_nonneg hκx hκz
  unfold gt1; positivity

lemma gt2_nn {κz σbar η : ℝ} (n : ℕ) (hκz : 0 ≤ κz) (hσ : 0 ≤ σbar) (hL : 0 ≤ lfun η) :
    0 ≤ gt2 κz σbar n η := by
  unfold gt2; positivity

lemma deltaOp_nn (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz μ lam η : ℝ} (n : ℕ) (hκx : 0 ≤ κx)
    (hκz : 0 ≤ κz) (hL : 0 ≤ lfun η) (hdz : 0 ≤ deltaZ M κz n μ η) (hl : 0 < lam)
    (hm : 0 < μ) : 0 ≤ deltaOp M κx κz n μ lam η := by
  have hk : 0 ≤ kap κx κz := mul_nonneg hκx hκz
  have h1 := gt1_nn n hκx hκz hL
  have hz : 0 ≤ gtz κz n η := by unfold gtz; positivity
  unfold deltaOp; positivity

lemma deltaPz_nn (M : KIVModel 𝒵 𝒳 Hx Hz) {κz μ η : ℝ} (n : ℕ) (hL : 0 ≤ lfun η)
    (hm : 0 < μ) : 0 ≤ deltaPz M κz n μ η := by
  unfold deltaPz; positivity

lemma Ceta_nn (η : ℝ) : 0 ≤ Ceta η := by unfold Ceta; positivity

end NN

end UniformKIV.FBA
set_option maxHeartbeats 4000000 in
open UniformKIV UniformKIV.D1 UniformKIV.GCB UniformKIV.FBA in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4) :
    ∃ (a K : ℝ), 0 < a ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (sampleLaw M n {D | 1 / (2 * (n : ℝ)) < (multLaw n {hm | K * (n : ℝ) ^ (-a) *
          Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖bootB M n D (μ n) (lam n) hm - ZB M n D (μ n) (lam n) hm‖}).toReal}).toReal ≤
        1 / (2 * (n : ℝ)) := by
  obtain ⟨cm, hcm⟩ := hA3
  obtain ⟨c1, c2, hD⟩ := hD1
  obtain ⟨N0, hN0⟩ := hbias
  obtain ⟨ε, hε, K, hK, hT⟩ := hTable2
  have hα0 := hA1.1
  have hα1 := hA1.2.1
  have hβ1 := hA2.2.1
  have hr0 := hA2.2.2.1
  have hβh : (1 : ℝ) / 2 ≤ β := hA2.1
  have hρx : 1 < ρx := hGx.1
  have hρx2 : ρx ≤ 2 := hGx.2.1
  have hμ0 : ∀ n, 0 < μ n := fun n => (hD n).1
  have hμ1 : ∀ n, μ n < 1 := fun n => (hD n).2.1
  have hl0 : ∀ n, 0 < lam n := fun n => (hD n).2.2.1
  have hl1 : ∀ n, lam n < 1 := fun n => (hD n).2.2.2.1
  have hT3 := hTable3.2.2.1
  have hA4 : 4 < 4 * α + 2 * ρx - 2 := by
    by_contra hc
    push_neg at hc
    rcases le_or_gt (4 * α + 2 * ρx - 2) 0 with h0 | h0
    · have := mul_nonpos_of_nonneg_of_nonpos hι0.le h0
      linarith
    · have : ι * (4 * α + 2 * ρx - 2) ≤ 1 * (4 * α + 2 * ρx - 2) :=
        mul_le_mul_of_nonneg_right hι1 h0.le
      linarith
  have hαh : 1 ≤ 2 * α := by linarith
  have hαι : 1 ≤ 2 * α * ι := by
    have h1 : ι * (2 * ρx - 2) ≤ ι * 2 := mul_le_mul_of_nonneg_left (by linarith) hι0.le
    have h2 : ι * (4 * α + 2 * ρx - 2) = 4 * (α * ι) + ι * (2 * ρx - 2) := by ring
    have h3 : 2 * α * ι = 2 * (α * ι) := by ring
    rw [h3]
    linarith
  have hrow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + ε) * lam n ^ (ρx + 2 * α) ≤ K := by
    intro n hn
    have h := (hT n hn).1
    have hlp : 0 < lam n ^ (ρx + 2 * α) := Real.rpow_pos_of_pos (hl0 n) _
    rw [Real.rpow_neg (hl0 n).le] at h
    calc (n : ℝ) ^ (1 + ε) * lam n ^ (ρx + 2 * α)
        ≤ K * (lam n ^ (ρx + 2 * α))⁻¹ * lam n ^ (ρx + 2 * α) :=
          mul_le_mul_of_nonneg_right h hlp.le
      _ = K := by field_simp
  have hp0 : 0 < ρx + 2 * α := by linarith
  have hlam_tend : Tendsto lam atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => lam n ^ (ρx + 2 * α)) atTop (nhds 0) := by
      have hlim : Tendsto (fun n : ℕ => K * ((n : ℝ) ^ (-(1 + ε)))) atTop (nhds 0) := by
        have := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 + ε)).comp
          tendsto_natCast_atTop_atTop
        simpa using this.const_mul K
      refine squeeze_zero' (Eventually.of_forall fun n => (Real.rpow_pos_of_pos (hl0 n) _).le)
        ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h := hrow n hn
      have hnpos : (0 : ℝ) < (n : ℝ) ^ (1 + ε) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv, le_div_iff₀ hnpos]
      linarith
    have h2 := h1.rpow_const (p := 1 / (ρx + 2 * α)) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h2
    refine h2.congr' (Eventually.of_forall fun n => ?_)
    rw [← Real.rpow_mul (hl0 n).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  set s := β / ι - 1 / 2 with hs
  have hs0 : 0 ≤ s := by
    have : β ≤ β / ι := by
      rw [le_div_iff₀ hι0]; exact mul_le_of_le_one_right (by linarith only [hβh]) hι1
    linarith
  have hratio : ∀ n, μ n ^ β / lam n ^ ((1 : ℝ) / 2) = lam n ^ s := by
    intro n
    have : μ n ^ β = lam n ^ (β / ι) := by
      rw [hregime n, ← Real.rpow_mul (hμ0 n).le]; congr 1; field_simp
    rw [this, ← Real.rpow_sub (hl0 n)]
  have hsc1 := specConst_le_one (by linarith : (0 : ℝ) ≤ β) hβ1
  obtain ⟨c, hc1, hcev⟩ : ∃ c < 1, ∀ᶠ n : ℕ in atTop,
      specConst β * r * μ n ^ β / lam n ^ ((1 : ℝ) / 2) ≤ c := by
    rcases hs0.lt_or_eq with hpos | hzero
    · refine ⟨1 / 2, by norm_num, ?_⟩
      have ht : Tendsto (fun n => specConst β * r * lam n ^ s) atTop (nhds 0) := by
        have := hlam_tend.rpow_const (p := s) (Or.inr hs0)
        rw [Real.zero_rpow hpos.ne'] at this
        simpa using this.const_mul (specConst β * r)
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
      rw [mul_div_assoc, hratio]; exact hn.le
    · refine ⟨r, ?_, Eventually.of_forall fun n => ?_⟩
      · have h := hN0 N0 le_rfl
        have e := hratio N0
        rw [← hzero, Real.rpow_zero,
          div_eq_one_iff_eq (Real.rpow_pos_of_pos (hl0 N0) _).ne'] at e
        rw [e] at h
        have := Real.rpow_pos_of_pos (hl0 N0) ((1 : ℝ) / 2)
        nlinarith only [h, this]
      · rw [mul_div_assoc, hratio, ← hzero, Real.rpow_zero, mul_one]
        nlinarith only [hsc1, hr0]
  have hden : 0 < 1 - c := by linarith only [hc1]
  set Kb := ‖w0‖ / (1 - c) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  have hκx0 := hM.2.2.2.1
  have hκz0 := hM.2.2.2.2.1
  have hρz1 : 1 < ρz := hGz.1
  have hρz2 : ρz ≤ 2 := hGz.2.1
  have hρ2 : ρx < 2 := by
    have h1 : 1 ≤ 1 / ι := by rw [le_div_iff₀ hι0]; linarith
    linarith [hTable3.1]
  obtain ⟨CE, hCE, hE1⟩ : ∃ C > (0 : ℝ), ∀ (n : ℕ) (μ lam η : ℝ), 0 < μ → μ ≤ lam → lam ≤ 1 →
      0 < η → η < 1 / 5 → max (Ndeltaz M κz μ η) (Ndelta M κx κz μ lam η) ≤ (n : ℝ) →
      1 - 5 * η ≤ (sampleLaw M n {D | ∃ u : Hx,
        hHat M n D μ lam - hml M μ lam = (n : ℝ)⁻¹ • ∑ i, U M μ lam (D i) + u ∧
          ‖u‖ ≤ C * (Vrate M n μ lam η + BrateE1 M n μ lam η)}).toReal := by
    obtain ⟨C, hC, h⟩ := theorem_E_1 κx κz σbar
    exact ⟨C, hC, h M hM⟩
  obtain ⟨Cz, hCz, hG1⟩ : ∃ Cz > (0 : ℝ), ∀ lam μ : ℝ, 0 < lam → 0 < μ →
      nz M μ ≤ Cz * μ ^ (-ρz) := by
    obtain ⟨Cx, hCx, Cz, hCz, h⟩ := lemma_G_1 ρx ρz ωx ωz clx cux clz cuz
    exact ⟨Cz, hCz, fun l m hl hm => (h M κx κz σbar hM hGx hGz l m hl hm).1⟩
  have hclz : 0 < clz := hGz.2.2.2.1
  have hωz : 0 < ωz := hGz.2.2.1
  set c0 := clz * ωz with hc0
  have hc0pos : 0 < c0 := mul_pos hclz hωz
  have hc0eig : c0 ≤ eigenvalue (Sz M) 1 := by
    have := (hGz.2.2.2.2.2 1 le_rfl).1
    simpa using this
  have hcm0 : 0 < cm := (hcm 0).1
  set Kb' := Kb + 1 with hKb'
  have hKb'0 : 0 < Kb' := by positivity
  set Ksum := Cz ^ ((3 : ℝ) / 2) * K ^ ((3 : ℝ) / 2) + Cz ^ ((1 : ℝ) / 2) * K + Cz * K +
    K ^ ((1 : ℝ) / 2) + Cz ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) + K ^ ((1 : ℝ) / 2) * Kb' +
    Cz * K ^ ((1 : ℝ) / 2) * Kb' + Cz ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) * Kb' with hKsum
  have hKsum0 : 0 < Ksum := by positivity
  set Kf := CE * Ksum / Real.sqrt cm + 1 with hKf
  have hKf0 : 0 < Kf := by positivity
  set c0' := c0 / (2 * (κz ^ 2 + 1) ^ 2) with hc0'
  have hc0'0 : 0 < c0' := by positivity
  set Cthr := 64 * κz ^ 2 * (Cz + 1) * K + 16 * κz ^ 2 / c0' * K +
    128 * (kap κx κz ^ 2 * (κz * Real.sqrt Cz + 4) + 8 * κz ^ 4 * κx ^ 2 + 8 * kap κx κz ^ 2 +
      32 * kap κx κz ^ 2 * κx ^ 2) * K with hCthr
  have hev2 : ∀ᶠ n : ℕ in atTop, 3 * Cthr ≤ (n : ℝ) ^ (7 * ε / 8) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  -- constants of the rate analysis (independent of `n`)
  have hσ0 : 0 < σbar := hM.2.2.2.2.2.1
  have hκ0 : 0 ≤ kap κx κz := mul_nonneg hκx0.le hκz0.le
  obtain ⟨cz, hcz⟩ : ∃ x : ℝ, x = 2 * κz * (Real.sqrt Cz + 4 * κz * Real.sqrt K) := ⟨_, rfl⟩
  have hcz0 : 0 ≤ cz := by rw [hcz]; positivity
  obtain ⟨cPz, hcPz⟩ : ∃ x : ℝ, x = 2 * (4 * κz ^ 2 * Real.sqrt K + κz ^ 2) := ⟨_, rfl⟩
  have hcPz0 : 0 ≤ cPz := by rw [hcPz]; positivity
  obtain ⟨cOp, hcOp⟩ : ∃ x : ℝ, x = 8 * kap κx κz ^ 2 * cz * Real.sqrt K +
      64 * kap κx κz ^ 2 * Real.sqrt K + 4 * κz ^ 2 * κx + 4 * kap κx κz +
      8 * kap κx κz * κx := ⟨_, rfl⟩
  have hcOp0 : 0 ≤ cOp := by rw [hcOp]; positivity
  obtain ⟨cP1, hcP1⟩ : ∃ x : ℝ, x = 8 * (κz ^ 2) ^ 2 * cz ^ 2 * K + 8 * κz ^ 4 * K +
      4 * Real.sqrt (κz ^ 6) * Real.sqrt Cz * Real.sqrt K + 2 * κz ^ 2 * Cz := ⟨_, rfl⟩
  have hcP10 : 0 ≤ cP1 := by rw [hcP1]; positivity
  obtain ⟨cP2, hcP2⟩ : ∃ x : ℝ, x = 8 * kap κx κz ^ 2 * cz ^ 2 * K + 8 * kap κx κz ^ 2 * K +
      4 * Real.sqrt (kap κx κz ^ 2 * κx ^ 2) * Real.sqrt Cz * Real.sqrt K +
      2 * κx ^ 2 * Cz := ⟨_, rfl⟩
  have hcP20 : 0 ≤ cP2 := by rw [hcP2]; positivity
  obtain ⟨cP3, hcP3⟩ : ∃ x : ℝ, x = 4 * kap κx κz ^ 2 * K +
      2 * Real.sqrt (kap κx κz ^ 2 * κx ^ 2) * Real.sqrt Cz * Real.sqrt K + κx ^ 2 * Cz :=
    ⟨_, rfl⟩
  have hcP30 : 0 ≤ cP3 := by rw [hcP3]; positivity
  obtain ⟨cP4, hcP4⟩ : ∃ x : ℝ, x = κz ^ 4 * (1 + 6 * Real.sqrt K) := ⟨_, rfl⟩
  have hcP40 : 0 ≤ cP4 := by rw [hcP4]; positivity
  obtain ⟨cG1, hcG1⟩ : ∃ x : ℝ, x = 7 * σbar ^ 2 * κz ^ 2 := ⟨_, rfl⟩
  have hcG10 : 0 ≤ cG1 := by rw [hcG1]; positivity
  obtain ⟨cG2, hcG2⟩ : ∃ x : ℝ, x = σbar ^ 2 * Cz + 4 * σbar ^ 2 * κz ^ 2 * K +
      2 * σbar ^ 2 * κz ^ 2 * Real.sqrt K := ⟨_, rfl⟩
  have hcG20 : 0 ≤ cG2 := by rw [hcG2]; positivity
  obtain ⟨cU, hcU⟩ : ∃ x : ℝ, x = (3 / 2) * κx * κz * Kb' + κz ^ 2 * κx * Kb' + σbar * κz / 2 +
      κx ^ 2 * κz * Kb' := ⟨_, rfl⟩
  have hcU0 : 0 ≤ cU := by rw [hcU]; positivity
  obtain ⟨cc, hcc⟩ : ∃ x : ℝ, x = 1 + 8 * kap κx κz + 4 * κz * σbar + 3 * cOp + cz + cPz +
      Real.sqrt cP1 + Real.sqrt cP2 + Real.sqrt cP3 + Real.sqrt cP4 + Real.sqrt cG1 +
      Real.sqrt cG2 + Kb' + κx * Kb' + 7 * cU + CE * Ksum := ⟨_, rfl⟩
  obtain ⟨hcc1, hcc2, hcc3, hcc4, hcc5, hcc6, hcc7, hcc8, hcc9, hcc10, hcc11, hcc12, hcc13,
      hcc14, hcc15, hcc16⟩ : 1 ≤ cc ∧ 8 * kap κx κz ≤ cc ∧ 4 * κz * σbar ≤ cc ∧ 3 * cOp ≤ cc ∧
      cz ≤ cc ∧ cPz ≤ cc ∧ Real.sqrt cP1 ≤ cc ∧ Real.sqrt cP2 ≤ cc ∧ Real.sqrt cP3 ≤ cc ∧
      Real.sqrt cP4 ≤ cc ∧ Real.sqrt cG1 ≤ cc ∧ Real.sqrt cG2 ≤ cc ∧ Kb' ≤ cc ∧
      κx * Kb' ≤ cc ∧ 7 * cU ≤ cc ∧ CE * Ksum ≤ cc := by
    have n1 := Real.sqrt_nonneg cP1
    have n2 := Real.sqrt_nonneg cP2
    have n3 := Real.sqrt_nonneg cP3
    have n4 := Real.sqrt_nonneg cP4
    have n5 := Real.sqrt_nonneg cG1
    have n6 := Real.sqrt_nonneg cG2
    have n7 : 0 ≤ 8 * kap κx κz := by positivity
    have n8 : 0 ≤ 4 * κz * σbar := by positivity
    have n9 : 0 ≤ κx * Kb' := by positivity
    have n10 : 0 ≤ CE * Ksum := by positivity
    rw [hcc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, hcOp0, hcz0, hcPz0, hKb'0, hcU0]
  have hcc0 : 0 ≤ cc := by linarith only [hcc1]
  obtain ⟨Cκ, hCκ⟩ : ∃ x : ℝ, x = 1 + kap κx κz + kap κx κz * κx + κx * κz ^ 2 := ⟨_, rfl⟩
  have hCκ0 : 0 ≤ Cκ := by rw [hCκ]; positivity
  obtain ⟨Kfin, hKfin⟩ : ∃ x : ℝ, x = 600 * Cκ * cc ^ 5 * Real.sqrt K / Real.sqrt cm + 1 :=
    ⟨_, rfl⟩
  have hKfin0 : 0 < Kfin := by rw [hKfin]; positivity
  have hev4 : ∀ᶠ n : ℕ in atTop,
      2 * (cz * Real.sqrt K) + 2 * (3 * cOp * Real.sqrt K) ≤ (n : ℝ) ^ (3 * ε / 8) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨ε / 8, Kfin, by positivity, hKfin0, ?_⟩
  filter_upwards [hcev, eventually_ge_atTop N0, eventually_ge_atTop 1,
    log_le_rpow_ev 168 2 (ε / 16) (by norm_num) (by norm_num) (by positivity), hev2, hev4]
    with n hcn hn0 hn1 hlog hthr hsm
  have hNge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hNpos : (0 : ℝ) < n := by linarith only [hNge]
  have hμl : μ n ≤ lam n := by
    rw [hregime n]
    have := Real.rpow_le_rpow_of_exponent_ge (hμ0 n) (hμ1 n).le hι1
    simpa using this
  obtain ⟨h1, h2⟩ := proposition_1_v2 M κx κz σbar hM α w0 hA1 β r hA2 hWS (μ n) (lam n)
    (hμ0 n) hμl (hl1 n).le (hN0 n hn0) 1
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at h1 h2
  set x := specConst β * r * μ n ^ β / lam n ^ ((1 : ℝ) / 2)
  have hl := hl0 n
  have hlα : 0 ≤ lam n ^ α := (Real.rpow_pos_of_pos hl _).le
  have hsα := specConst_le_one hα0 hα1
  have hsα0 := specConst_nonneg hα0 hα1
  have hdb : ‖M.h0 - hml M (μ n) (lam n)‖ ≤ Kb * lam n ^ α := by
    rw [norm_sub_rev]
    refine (h1.trans h2).trans ?_
    rw [hKb, div_mul_eq_mul_div]
    have hnum : specConst α * lam n ^ α * ‖w0‖ ≤ ‖w0‖ * lam n ^ α := by
      have := mul_le_mul_of_nonneg_right hsα (mul_nonneg hlα (norm_nonneg w0))
      linarith only [this, show specConst α * lam n ^ α * ‖w0‖ = specConst α * (lam n ^ α * ‖w0‖) by ring,
        show ‖w0‖ * lam n ^ α = 1 * (lam n ^ α * ‖w0‖) by ring]
    calc specConst α * lam n ^ α * ‖w0‖ / (1 - x) ≤ ‖w0‖ * lam n ^ α / (1 - x) :=
          div_le_div_of_nonneg_right hnum (by linarith only [hcn, hden])
      _ ≤ ‖w0‖ * lam n ^ α / (1 - c) :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hlα) hden (by linarith only [hcn])
  have hbias' : biasNorm M (μ n) (lam n) ≤ Kb' * lam n ^ α := by
    unfold biasNorm
    calc ‖M.h0 - hml M (μ n) (lam n)‖ ≤ Kb * lam n ^ α := hdb
      _ ≤ Kb' * lam n ^ α := mul_le_mul_of_nonneg_right (by linarith only [hKb']) hlα
  -- local abbreviations
  set m := μ n with hmdef
  set l := lam n with hldef
  have hm0 : 0 < m := hμ0 n
  have hm1 : m < 1 := hμ1 n
  have hl1' : l < 1 := hl1 n
  set η : ℝ := 1 / (84 * (n : ℝ) ^ 2) with hη
  have hη0 : 0 < η := by positivity
  have hη5 : η < 1 / 5 := by
    rw [hη, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hNge
    linarith only [this]
  set L := lfun η with hLdef
  have hL : L = Real.log (168 * (n : ℝ) ^ (2 : ℝ)) := by
    rw [hLdef, lfun, Real.rpow_two, hη]; congr 1; field_simp; ring
  have hL1 : 1 ≤ L := by
    rw [hL, Real.rpow_two, Real.le_log_iff_exp_le (by positivity)]
    have he := Real.exp_one_lt_d9
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hNge
    linarith only [he, hn2]
  have hLle : L ≤ (n : ℝ) ^ (ε / 16) := by rw [hL]; exact hlog
  obtain ⟨-, -, r3, r4, r5, r6, r7, -, -⟩ := hT n hn1
  -- effective dimension bounds
  have hnz0 := nz_nonneg M hM hm0
  have hnzZ : nz M m ≤ Cz * m ^ (-ρz) := hG1 l m hl hm0
  have hnzlow := nz_lower M hM hm0 hc0pos hc0eig hm1.le
  -- elementary power bounds
  have hl1p : ∀ p : ℝ, p ≤ 0 → 1 ≤ l ^ p := fun p hp =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1'.le hp
  have hm3 : m ^ (-3 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) :=
    le_trans (le_mul_of_one_le_right (Real.rpow_nonneg hm0.le _) (hl1p _ (by linarith only [hρx2]))) r7
  have hmi : m ^ (-3 : ℝ) = m⁻¹ ^ 3 := by
    rw [Real.rpow_neg hm0.le, inv_pow]; norm_cast
  have hmK : m⁻¹ ^ 3 ≤ K * (n : ℝ) ^ (1 - ε) := hmi ▸ hm3
  have hZ2 : Cz * m ^ (-ρz) ≤ Cz * m⁻¹ ^ 2 := by
    have : m ^ (-ρz) ≤ m ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le (by linarith only [hρz2])
    rw [show m ^ (-2 : ℝ) = m⁻¹ ^ 2 by rw [Real.rpow_neg hm0.le, inv_pow]; norm_cast] at this
    exact mul_le_mul_of_nonneg_left this hCz.le
  have hZK : Cz * m ^ (-ρz) ≤ Cz * (K * (n : ℝ) ^ (1 - ε)) := by
    have h1 : m ^ (-ρz) ≤ m ^ (-(1 + ρz)) :=
      Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le (by linarith only [])
    have h2 : m ^ (-(1 + ρz)) ≤ K * (n : ℝ) ^ (1 - ε) :=
      le_trans (le_mul_of_one_le_right (Real.rpow_nonneg hm0.le _) (hl1p _ (by linarith only [hρx2]))) r6
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hCz.le
  have hm1K : 1 / m ≤ K * (n : ℝ) ^ (1 - ε) := by
    have := r3; rw [Real.rpow_neg_one] at this; rw [one_div]; exact this
  have hsqnz : Real.sqrt (nz M m) ≤ Real.sqrt Cz * m⁻¹ := by
    rw [← Real.sqrt_sq (inv_pos.2 hm0).le, ← Real.sqrt_mul hCz.le]
    exact Real.sqrt_le_sqrt (hnzZ.trans hZ2)
  have hX0 : 0 ≤ (n : ℝ) ^ (1 - ε) := Real.rpow_nonneg hNpos.le _
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  -- sample-size thresholds
  have hNdz : Ndeltaz M κz m η ≤ (64 * κz ^ 2 * (Cz + 1) * K) * (L ^ 2 * (n : ℝ) ^ (1 - ε)) := by
    unfold Ndeltaz; rw [← hLdef]
    refine (ndz_bound hL1 (mul_le_mul_of_nonneg_left (hnzZ.trans hZK) hL0) hm1K hK.le hX0
      hCz.le).trans (le_of_eq (by ring))
  have hnOne : nOne M κz m ≤ (16 * κz ^ 2 / c0' * K) * (L ^ 2 * (n : ℝ) ^ (1 - ε)) := by
    unfold nOne
    exact (none_bound hc0'0 hnzlow hm0 hm1 hmK hL1 hK.le hX0).trans (le_of_eq (by ring))
  have hnTwo : nTwo M κx κz m l η ≤ (128 * (kap κx κz ^ 2 * (κz * Real.sqrt Cz + 4) +
      8 * κz ^ 4 * κx ^ 2 + 8 * kap κx κz ^ 2 + 32 * kap κx κz ^ 2 * κx ^ 2) * K) *
      (L ^ 2 * (n : ℝ) ^ (1 - ε)) := by
    unfold nTwo; rw [← hLdef]
    exact (ntwo_bound hm0 hμl hm1 hsqnz hmK hL0 hκz0.le).trans (le_of_eq (by ring))
  have hT0 : 0 ≤ L ^ 2 * (n : ℝ) ^ (1 - ε) := mul_nonneg (sq_nonneg _) hX0
  have q1 : 0 ≤ 64 * κz ^ 2 * (Cz + 1) * K := by positivity
  have q2 : 0 ≤ 16 * κz ^ 2 / c0' * K := by positivity
  have q3 : 0 ≤ 128 * (kap κx κz ^ 2 * (κz * Real.sqrt Cz + 4) + 8 * κz ^ 4 * κx ^ 2 +
      8 * kap κx κz ^ 2 + 32 * kap κx κz ^ 2 * κx ^ 2) * K := by positivity
  have hC0 : 0 ≤ Cthr := by rw [hCthr]; exact add_nonneg (add_nonneg q1 q2) q3
  have hthr1 : Cthr ≤ (n : ℝ) ^ (7 * ε / 8) := by linarith only [hthr, hC0]
  have hthrE : max (Ndeltaz M κz m η) (Ndelta M κx κz m l η) ≤ (n : ℝ) := by
    unfold Ndelta
    refine max_le (thr_all hNge hL0 hLle hthr1 hC0 ?_)
      (max_le (thr_all hNge hL0 hLle hthr1 hC0 ?_) (thr_all hNge hL0 hLle hthr1 hC0 ?_))
    · rw [hCthr]; exact le_sum3_1 q2 q3 hT0 hNdz
    · rw [hCthr]; exact le_sum3_2 q1 q3 hT0 hnOne
    · rw [hCthr]; exact le_sum3_3 q1 q2 hT0 hnTwo
  have hthrF : max (Ndeltaz M κz m η) (3 * Ndelta M κx κz m l η) ≤ (n : ℝ) := by
    have hC3 : 0 ≤ 3 * Cthr := by linarith only [hC0]
    have hCT : 0 ≤ Cthr * (L ^ 2 * (n : ℝ) ^ (1 - ε)) := mul_nonneg hC0 hT0
    have hNd : Ndelta M κx κz m l η ≤ Cthr * (L ^ 2 * (n : ℝ) ^ (1 - ε)) := by
      unfold Ndelta; rw [hCthr]
      exact max_le (le_sum3_2 q1 q3 hT0 hnOne) (le_sum3_3 q1 q2 hT0 hnTwo)
    have hNdz' : Ndeltaz M κz m η ≤ Cthr * (L ^ 2 * (n : ℝ) ^ (1 - ε)) := by
      rw [hCthr]; exact le_sum3_1 q2 q3 hT0 hNdz
    refine max_le (thr_all hNge hL0 hLle hthr hC3 ?_) (thr_all hNge hL0 hLle hthr hC3 ?_)
    · linarith only [hNdz', hCT]
    · linarith only [hNd]
  -- Theorem E.1
  have hE := hE1 n m l η hm0 hμl hl1'.le hη0 hη5 hthrE
  have hVr := vrate_le' (V := Vrate M n m l η) (by unfold Vrate; rw [← hLdef]) hnz0 hnzZ hL0
    hNpos hl hm0
  have hBr := brate_le' (V := BrateE1 M n m l η) (Kb := Kb') (α := α)
    (by unfold BrateE1; rw [← hLdef]; rfl) hnz0 hnzZ hL0 hNpos hl hm0 (norm_nonneg _) hbias'
  have htot := total hm0 hμl hl1' hNge hL1 hρx hρ2.le hρz1 hρz2 hα0 hK hCz hKb'0 hε r4 r5 r6 r7
  have hmt := (hcm n).2
  have hlamm : l ^ (-ρx / 2) ≤ Real.sqrt (mtilde M m l) / Real.sqrt cm := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hcm0), show l ^ (-ρx / 2) = Real.sqrt (l ^ (-ρx)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le]; ring_nf,
      ← Real.sqrt_mul (Real.rpow_nonneg hl.le _)]
    exact Real.sqrt_le_sqrt (by rw [mul_comm]; exact hmt)
  have hinv : l ^ (ρx / 2) * l ^ (-ρx / 2) = 1 := by
    rw [← Real.rpow_add hl]; ring_nf; exact Real.rpow_zero _
  -- the atoms of Theorem F.1's bound
  have hl1 : l ≤ 1 := hl1'.le
  have hs0 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hLn : 0 ≤ lfun η := hL0
  have hLL : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hL0 hL1
  have hdzB : deltaZ M κz n m η ≤ cz * L * ((Real.sqrt n)⁻¹ * mo m l (ρz / 2) 0) := by
    rw [hcz]
    exact dz_le hm0 hμl hl1 hNge hK.le hε.le hρx2 hρz1.le r7 hL0 hnz0 hnzZ hCz.le hκz0.le
  have hdz0 : 0 ≤ deltaZ M κz n m η := deltaZ_nn M n hκz0.le hL0 hm0
  have hmoZ := via7' hm0 hμl hl1 hNpos hK.le r7 (a := ρz / 2) (b := 0) (by linarith only [hρz2])
    (by linarith only [hρx2, hρz2])
  have huZ0 : 0 ≤ (Real.sqrt n)⁻¹ * mo m l (ρz / 2) 0 := mul_nonneg hs0 (mo_nonneg hm0 hl _ _)
  have hcO3 : 0 ≤ 3 * cOp * Real.sqrt K := by positivity
  have hcz3 : 0 ≤ cz * Real.sqrt K := by positivity
  have hdz2 : deltaZ M κz n m η ≤ 1 / 2 := by
    refine small hNge hL1 hLle hcz0 hK.le ?_ hmoZ huZ0 (by linarith only [hsm, hcO3])
    have := mul_le_mul_of_nonneg_left hLL (mul_nonneg hcz0 huZ0)
    linarith only [this, hdzB]
  have hopB : 3 * deltaOp M κx κz n m l η ≤
      3 * cOp * L ^ 2 * ((Real.sqrt n)⁻¹ * mo m l 1 (-1 / 2)) := by
    have h := dop_le hm0 hμl hl1 hNge hK.le hε.le hL1 hρx2 hρz2 r7 hκ0 hκx0.le hκz0.le hdz0 hcz0
      hdzB (g1 := gt1 κx κz n η) (gz := gtz κz n η) rfl rfl
    rw [← hcOp] at h
    unfold deltaOp; linarith only [h]
  have hmoB := via7' hm0 hμl hl1 hNpos hK.le r7 (a := 1) (b := -1 / 2) (by norm_num)
    (by linarith only [hρx2])
  have huB0 : 0 ≤ (Real.sqrt n)⁻¹ * mo m l 1 (-1 / 2) := mul_nonneg hs0 (mo_nonneg hm0 hl _ _)
  have hdB2 : 3 * deltaOp M κx κz n m l η ≤ 1 / 2 :=
    small hNge hL1 hLle (by positivity : 0 ≤ 3 * cOp) hK.le hopB hmoB huB0
      (by linarith only [hsm, hcz3])
  have hdB0 : 0 ≤ 3 * deltaOp M κx κz n m l η :=
    mul_nonneg (by norm_num) (deltaOp_nn M n hκx0.le hκz0.le hL0 hdz0 hl hm0)
  have hdBc : 3 * deltaOp M κx κz n m l η ≤ cc * L ^ 2 * ((Real.sqrt n)⁻¹ * mo m l 1 (-1 / 2)) :=
    upc hopB hcc4 (by positivity) huB0
  have hdzc : deltaZ M κz n m η ≤ cc * L * ((Real.sqrt n)⁻¹ * mo m l (ρz / 2) 0) :=
    upc hdzB hcc5 hL0 huZ0
  have hdPzB : deltaPz M κz n m η ≤ cPz * L * ((Real.sqrt n)⁻¹ * mo m l (1 / 2) 0) := by
    rw [hcPz]; exact dPz_le hm0 hμl hl1 hNge hK.le hε.le hρx2 r7 hL0 (trz1_le M hM hm0)
  have hdPzc : deltaPz M κz n m η ≤ cc * L * ((Real.sqrt n)⁻¹ * mo m l (1 / 2) 0) :=
    upc hdPzB hcc6 hL0 (mul_nonneg hs0 (mo_nonneg hm0 hl _ _))
  have hdPz0 : 0 ≤ deltaPz M κz n m η := deltaPz_nn M n hL0 hm0
  have hP1 : deltaPmu M κz n m η ≤ cP1 * L ^ 2 * mo m l ρz 0 := by
    rw [hcP1]
    exact dmu_le hm0 hμl hl1 hNge hK.le hε.le hL1 hρx2 hρz1.le r7 (A := κz ^ 2) (B := κz ^ 4)
      (C := κz ^ 6) (D := κz ^ 2) (by positivity) (by positivity) (by positivity) (by positivity)
      hdz0 hdz2 hcz0 hdzB hnzZ hCz.le
  have hq1 : Real.sqrt (deltaPmu M κz n m η) ≤ cc * L * mo m l (ρz / 2) 0 :=
    upc (sqrt_atom hm0 hl hP1 hcP10 hL0) hcc7 hL0 (mo_nonneg hm0 hl _ _)
  have hP2 : deltaPPmu M κx κz n m η ≤ cP2 * L ^ 2 * mo m l ρz 0 := by
    rw [hcP2]
    exact dmu_le hm0 hμl hl1 hNge hK.le hε.le hL1 hρx2 hρz1.le r7 (A := kap κx κz)
      (B := kap κx κz ^ 2) (C := kap κx κz ^ 2 * κx ^ 2) (D := κx ^ 2) hκ0 (by positivity)
      (by positivity) (by positivity) hdz0 hdz2 hcz0 hdzB hnzZ hCz.le
  have hq2 : Real.sqrt (deltaPPmu M κx κz n m η) ≤ cc * L * mo m l (ρz / 2) 0 :=
    upc (sqrt_atom hm0 hl hP2 hcP20 hL0) hcc8 hL0 (mo_nonneg hm0 hl _ _)
  have hP3 : deltaPPPmu M κx κz n m η ≤ cP3 * L ^ 2 * mo m l ρz 0 := by
    rw [hcP3]
    exact dmu3_le hm0 hμl hl1 hNge hK.le hε.le hL1 hρx2 hρz1.le r7 (B := kap κx κz ^ 2)
      (C := kap κx κz ^ 2 * κx ^ 2) (D := κx ^ 2) (by positivity) (by positivity)
      (by positivity) hnzZ hCz.le
  have hq3 : Real.sqrt (deltaPPPmu M κx κz n m η) ≤ cc * L * mo m l (ρz / 2) 0 :=
    upc (sqrt_atom hm0 hl hP3 hcP30 hL0) hcc9 hL0 (mo_nonneg hm0 hl _ _)
  have hP4 : deltaPPPPmu M κz n m η ≤ cP4 * L ^ 2 * mo m l 1 0 := by
    rw [hcP4]
    exact dmu4_le hm0 hμl hl1 hNge hK.le hε.le hL1 hρx2 r7 (trz1_le M hM hm0)
  have hq4 : Real.sqrt (deltaPPPPmu M κz n m η) ≤ cc * L * mo m l (1 / 2) 0 :=
    upc (sqrt_atom hm0 hl hP4 hcP40 hL0) hcc10 hL0 (mo_nonneg hm0 hl _ _)
  have hG1 : gammaP κz σbar n η ≤ cG1 * L ^ 2 := by
    rw [hcG1]; exact gp_le hNge hL1
  have hgp : Real.sqrt (gammaP κz σbar n η) ≤ cc * L :=
    (sqrt_atom' hG1 hcG10 hL0).trans (mul_le_mul_of_nonneg_right hcc11 hL0)
  have hG2 : gammaPP M κz σbar n m η ≤ cG2 * L ^ 2 * mo m l ρz 0 := by
    rw [hcG2]; exact gpp_le hm0 hμl hl1 hNge hK.le hε.le hL1 hρx2 hρz1.le r7 hnzZ hCz.le
  have hgpp : Real.sqrt (gammaPP M κz σbar n m η) ≤ cc * L * mo m l (ρz / 2) 0 :=
    upc (sqrt_atom hm0 hl hG2 hcG20 hL0) hcc12 hL0 (mo_nonneg hm0 hl _ _)
  have hbmo : biasNorm M m l ≤ Kb' * mo m l 0 α := by
    rw [show mo m l 0 α = l ^ α by unfold mo; simp]; exact hbias'
  have hbc : biasNorm M m l ≤ cc * mo m l 0 α :=
    hbmo.trans (mul_le_mul_of_nonneg_right hcc13 (mo_nonneg hm0 hl _ _))
  have hvb : projBias M m l ≤ κx * biasNorm M m l := by
    unfold projBias biasNorm
    calc Real.sqrt ⟪S M (M.h0 - hml M m l), Rz M m (S M (M.h0 - hml M m l))⟫_ℝ ≤
          Real.sqrt (κx ^ 2 * ‖M.h0 - hml M m l‖ ^ 2) :=
          Real.sqrt_le_sqrt (proj_bias_le M hM hm0 _)
      _ = κx * ‖M.h0 - hml M m l‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hκx0.le, Real.sqrt_sq (norm_nonneg _)]
  have hvc : projBias M m l ≤ cc * mo m l 0 α := by
    refine hvb.trans ((mul_le_mul_of_nonneg_left hbmo hκx0.le).trans ?_)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcc14 (mo_nonneg hm0 hl _ _)
  have hCeta : Ceta η ≤ 3 * lfun η := by unfold Ceta; exact ceta_le hη0 (by linarith only [hη5]) hL1
  have hCeta0 : 0 ≤ Ceta η := Ceta_nn η
  have hg10 : 0 ≤ gt1 κx κz n η := gt1_nn n hκx0.le hκz0.le hL0
  have hg20 : 0 ≤ gt2 κz σbar n η := gt2_nn n hκz0.le hσ0.le hL0
  have hg1 : gt1 κx κz n η ≤ cc * L * (Real.sqrt n)⁻¹ := by
    have e : gt1 κx κz n η = 8 * kap κx κz * L * (Real.sqrt n)⁻¹ := by
      rw [hLdef]; unfold gt1; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc2 hL0) hs0
  have hg2 : gt2 κz σbar n η ≤ cc * L * (Real.sqrt n)⁻¹ := by
    have e : gt2 κz σbar n η = 4 * κz * σbar * L * (Real.sqrt n)⁻¹ := by
      rw [hLdef]; unfold gt2; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc3 hL0) hs0
  -- the almost-sure bound on `U` and the Bernstein event
  obtain ⟨a, ha⟩ : ∃ x : ℝ, x = cU * (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]; exact mul_nonneg hcU0 (add_nonneg (mo_nonneg hm0 hl _ _) (mo_nonneg hm0 hl _ _))
  have hUa : ∀ᵐ o ∂M.P, ‖U M m l o‖ ≤ a := by
    filter_upwards [hM.2.2.2.2.2.2.2.2.2.2.1] with o ho
    rw [ha, hcU]
    exact (U_bound M hM hm0 hl o ho).trans
      (uA_le hm0 hμl hl1 hκx0.le hκz0.le hσ0.le (norm_nonneg _) hKb'0.le hbmo)
  have hBern := meanU_tail M hM hm0 hl a ha0 hUa n hn1 η hη0 (by linarith only [hη5])
  have hmeasU : Measurable fun D : Fin n → 𝒵 × 𝒳 × ℝ =>
      ‖(n : ℝ)⁻¹ • ∑ i, U M m l (D i)‖ :=
    ((Finset.measurable_sum _
      (fun i _ => (U_meas M hM hm0 hl).comp (measurable_pi_apply i))).const_smul _).norm
  set Bad2 := {D : Fin n → 𝒵 × 𝒳 × ℝ | (3 * a * Real.sqrt (Real.log (2 / η)) +
      4 * a * Real.log (2 / η)) / Real.sqrt n < ‖(n : ℝ)⁻¹ • ∑ i, U M m l (D i)‖} with hBad2
  have hB2m : MeasurableSet Bad2 := measurableSet_lt measurable_const hmeasU
  set G := {D : Fin n → 𝒵 × 𝒳 × ℝ | ∃ u : Hx,
      hHat M n D m l - hml M m l = (n : ℝ)⁻¹ • ∑ i, U M m l (D i) + u ∧
        ‖u‖ ≤ CE * (Vrate M n m l η + BrateE1 M n m l η)} with hG
  obtain ⟨w', hVBw, htot'⟩ : ∃ w', Vrate M n m l η + BrateE1 M n m l η ≤ w' ∧
      Real.sqrt n * l ^ (ρx / 2) * w' ≤ Ksum * L ^ 4 * (n : ℝ) ^ (-ε / 2) :=
    ⟨_, add_le_add hVr hBr, htot⟩
  have hlog2 : Real.log (2 / η) = L := by rw [hLdef]; rfl
  have hsn : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt n = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.2 hNpos).ne'
  -- on the good event, Theorem F.1's bound is at most `Kfin n^{-ε/8} √m̃`
  have hgood : ∀ D ∈ G, D ∉ Bad2 → boundF1 M κx κz σbar n D m l η ≤
      Kfin * (n : ℝ) ^ (-(ε / 8)) * Real.sqrt (mtilde M m l) := by
    rintro D ⟨u, hu, hun⟩ hD2
    have hmean : ‖(n : ℝ)⁻¹ • ∑ i, U M m l (D i)‖ ≤ (3 * a * Real.sqrt (Real.log (2 / η)) +
        4 * a * Real.log (2 / η)) / Real.sqrt n := not_lt.1 hD2
    rw [hlog2] at hmean
    have h7 : (3 * a * Real.sqrt L + 4 * a * L) / Real.sqrt n ≤
        cc * L * ((Real.sqrt n)⁻¹ * (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2))) := by
      have hsl := sqrtL_le hL1
      have h1 : 3 * a * Real.sqrt L + 4 * a * L ≤ 7 * a * L := by
        have := mul_le_mul_of_nonneg_left hsl (by positivity : (0 : ℝ) ≤ 3 * a)
        linarith only [this]
      have hmo0 : 0 ≤ (Real.sqrt n)⁻¹ * (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2)) :=
        mul_nonneg hs0 (add_nonneg (mo_nonneg hm0 hl _ _) (mo_nonneg hm0 hl _ _))
      calc (3 * a * Real.sqrt L + 4 * a * L) / Real.sqrt n ≤ 7 * a * L / Real.sqrt n :=
            div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = 7 * cU * L * ((Real.sqrt n)⁻¹ * (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2))) := by
            rw [ha]; ring
        _ ≤ _ := upc le_rfl hcc15 hL0 hmo0
    have hVB0 : 0 ≤ CE * w' :=
      (norm_nonneg u).trans (hun.trans (mul_le_mul_of_nonneg_left hVBw hCE.le))
    have hDhml : DeltaHml M n D m l ≤ cc * L * ((Real.sqrt n)⁻¹ *
        (mo m l (1 / 2) (-1 / 2) + mo m l 1 (α - 1 / 2))) + CE * w' := by
      have e : DeltaHml M n D m l = ‖(n : ℝ)⁻¹ • ∑ i, U M m l (D i) + u‖ := by
        unfold DeltaHml; rw [norm_sub_rev, hu]
      rw [e]
      calc ‖(n : ℝ)⁻¹ • ∑ i, U M m l (D i) + u‖ ≤
            ‖(n : ℝ)⁻¹ • ∑ i, U M m l (D i)‖ + ‖u‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (hmean.trans h7)
            (hun.trans (mul_le_mul_of_nonneg_left hVBw hCE.le))
    have hDh : DeltaH M n D m l ≤ biasNorm M m l + DeltaHml M n D m l := by
      unfold DeltaH DeltaHml biasNorm
      calc ‖M.h0 - hHat M n D m l‖ = ‖(M.h0 - hml M m l) + (hml M m l - hHat M n D m l)‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hVB : l ^ (ρx / 2) * (CE * w') ≤
        cc * L ^ 4 * (n : ℝ) ^ (-ε / 2) * (Real.sqrt n)⁻¹ := by
      have hp : 0 ≤ L ^ 4 * (n : ℝ) ^ (-ε / 2) * (Real.sqrt n)⁻¹ := by positivity
      calc l ^ (ρx / 2) * (CE * w') =
            CE * (Real.sqrt n)⁻¹ * (Real.sqrt n * l ^ (ρx / 2) * w') := by
            rw [show CE * (Real.sqrt n)⁻¹ * (Real.sqrt n * l ^ (ρx / 2) * w') =
              CE * ((Real.sqrt n)⁻¹ * Real.sqrt n) * (l ^ (ρx / 2) * w') by ring, hsn]; ring
        _ ≤ CE * (Real.sqrt n)⁻¹ * (Ksum * L ^ 4 * (n : ℝ) ^ (-ε / 2)) :=
            mul_le_mul_of_nonneg_left htot' (by positivity)
        _ = (CE * Ksum) * (L ^ 4 * (n : ℝ) ^ (-ε / 2) * (Real.sqrt n)⁻¹) := by ring
        _ ≤ cc * (L ^ 4 * (n : ℝ) ^ (-ε / 2) * (Real.sqrt n)⁻¹) :=
            mul_le_mul_of_nonneg_right hcc16 hp
        _ = _ := by ring
    have hcore := boundF1_core M κx κz σbar n D hm0 hμl hl1 hNge hε.le hK.le hL1 hcc1 hρx.le hρx2
      hρz1.le hα0 r4 r5 r6 r7 hκx0.le hκz0.le hCeta0 hCeta hg10 hg20 hdB0 hdz0 hdPz0
      (norm_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) hVB0 hg1 hg2 hdB2
      hdBc hdzc hdPzc hq1 hq2 hq3 hq4 hgp hgpp hbc hvc hDhml hVB hDh
    rw [← hCκ] at hcore
    rw [hKfin]
    exact final2 hNge hl hL0 hLle hcm0 hε.le (by positivity) hcore hinv hlamm
  -- probability bookkeeping
  haveI : IsProbabilityMeasure M.P := hM.1
  haveI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  haveI : IsProbabilityMeasure (multLaw n) := by unfold multLaw; infer_instance
  have hBm := boundF1_meas M hM.2.1 hM.2.2.1 κx κz σbar n η hm0 hl
  have hdm := diff_meas M hM.2.1 hM.2.2.1 n hm0 hl
  set S := {p : (Fin n → 𝒵 × 𝒳 × ℝ) × (Fin n → Fin n → ℝ) |
    boundF1 M κx κz σbar n p.1 m l η < ‖bootB M n p.1 m l p.2 - ZB M n p.1 m l p.2‖} with hSdef
  have hSm : MeasurableSet S := measurableSet_lt (hBm.comp measurable_fst) hdm
  have hF := theorem_F_1 M κx κz σbar hM n m l η hm0 hμl hl1 hη0 (by linarith only [hη5]) hthrF hdB2 hdz2
  have hcompl : {p : (Fin n → 𝒵 × 𝒳 × ℝ) × (Fin n → Fin n → ℝ) |
      ‖bootB M n p.1 m l p.2 - ZB M n p.1 m l p.2‖ ≤ boundF1 M κx κz σbar n p.1 m l η} = Sᶜ := by
    ext p; simp [hSdef, not_lt]
  rw [hcompl, prob_compl_eq_one_sub hSm,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hF
  have hJ : (((sampleLaw M n).prod (multLaw n)) S).toReal ≤ 15 * η := by linarith only [hF]
  have hT3 := markov_prod (sampleLaw M n) (multLaw n) hSm (c := 1 / (2 * (n : ℝ)))
    (by positivity) hJ
  set T3 := {D : Fin n → 𝒵 × 𝒳 × ℝ |
    1 / (2 * (n : ℝ)) < ((multLaw n) (Prod.mk D ⁻¹' S)).toReal} with hT3def
  have hT3m : MeasurableSet T3 :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left hSm).ennreal_toReal
  set S' := {p : (Fin n → 𝒵 × 𝒳 × ℝ) × (Fin n → Fin n → ℝ) |
    Kfin * (n : ℝ) ^ (-(ε / 8)) * Real.sqrt (mtilde M m l) <
      ‖bootB M n p.1 m l p.2 - ZB M n p.1 m l p.2‖} with hS'def
  have hS'm : MeasurableSet S' := measurableSet_lt measurable_const hdm
  set T := {D : Fin n → 𝒵 × 𝒳 × ℝ | 1 / (2 * (n : ℝ)) < (multLaw n {hm |
      Kfin * (n : ℝ) ^ (-(ε / 8)) * Real.sqrt (mtilde M m l) <
        ‖bootB M n D m l hm - ZB M n D m l hm‖}).toReal} with hTdef
  have hTm : MeasurableSet T :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left hS'm).ennreal_toReal
  set Y := T \ (Bad2 ∪ T3) with hY
  have hYm : MeasurableSet Y := hTm.diff (hB2m.union hT3m)
  have hdisj : Disjoint G Y := by
    rw [Set.disjoint_left]
    rintro D hDG ⟨hDT, hDn⟩
    apply hDn
    by_cases hD2 : D ∈ Bad2
    · exact Or.inl hD2
    · right
      have hb := hgood D hDG hD2
      show 1 / (2 * (n : ℝ)) < ((multLaw n) (Prod.mk D ⁻¹' S)).toReal
      refine lt_of_lt_of_le hDT (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
      intro hm hhm
      show boundF1 M κx κz σbar n D m l η < _
      exact lt_of_le_of_lt hb hhm
  have hsumG : sampleLaw M n G + sampleLaw M n Y ≤ 1 := by
    rw [← measure_union hdisj hYm]; exact prob_le_one
  have hrealG : (sampleLaw M n G).toReal + (sampleLaw M n Y).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hsumG)
  have hY5 : (sampleLaw M n Y).toReal ≤ 5 * η := by linarith only [hE, hrealG]
  have hTsub : T ⊆ Y ∪ Bad2 ∪ T3 := by
    intro D hD
    by_cases h1 : D ∈ Bad2 ∪ T3
    · rcases h1 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · exact Or.inl (Or.inl ⟨hD, h1⟩)
  have hTle : sampleLaw M n T ≤ sampleLaw M n Y + sampleLaw M n Bad2 + sampleLaw M n T3 :=
    (measure_mono hTsub).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  have hfin1 : sampleLaw M n Y + sampleLaw M n Bad2 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hTreal : (sampleLaw M n T).toReal ≤ (sampleLaw M n Y).toReal +
      (sampleLaw M n Bad2).toReal + (sampleLaw M n T3).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← ENNReal.toReal_add hfin1 (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, measure_ne_top _ _⟩) hTle
  have e30 : 15 * η / (1 / (2 * (n : ℝ))) = 30 * n * η := by field_simp; ring
  rw [e30] at hT3
  have hη' : η * (84 * (n : ℝ) ^ 2) = 1 := by rw [hη]; field_simp
  have hfinal : 5 * η + η + 30 * n * η ≤ 1 / (2 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 0 ≤ η * (n : ℝ) * ((n : ℝ) - 1) :=
      mul_nonneg (mul_nonneg hη0.le hNpos.le) (by linarith only [hNge])
    have h2 : 0 ≤ η * (n : ℝ) := mul_nonneg hη0.le hNpos.le
    linarith only [hη', h1, h2]
  linarith only [hTreal, hY5, hBern, hT3, hfinal]
