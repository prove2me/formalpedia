-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lemma_A_1_ergodicity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:49:39.975741+00:00
-- url     : https://prove2.me/submissions/66b8c630-56c0-4448-bbf5-9837030acdda

import Mathlib
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_8b.hex_fa.Def_GPhNGIDiffusion_EMError_Distances
import Theorems.hex_33.hex_28.Thm_GPhNGIDiffusion_EMError_transition_markov
import Theorems.hex_32.hex_d5.Thm_GPhNGIDiffusion_EMError_transition_minorization
import Theorems.hex_74.hex_24.Thm_GPhNGIDiffusion_EMError_harris_weighted_tv
import Theorems.hex_63.hex_4f.Thm_GPhNGIDiffusion_EMError_lemma_A_1_moments

open GPhNGIDiffusion.EMError MeasureTheory Set Matrix
open scoped NNReal RealInnerProductSpace

namespace ErgX

variable {d : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def mvC (A : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A

lemma mv_eq (A : Matrix (Fin d) (Fin d) ℝ) (x : E d) : mv A x = mvC A x := rfl

lemma norm_mv_le (A : Matrix (Fin d) (Fin d) ℝ) (x : E d) : ‖mv A x‖ ≤ ‖mvC A‖ * ‖x‖ := by
  rw [mv_eq]; exact (mvC A).le_opNorm x

noncomputable def oneE (d : ℕ) : E d := WithLp.toLp 2 (fun _ => 1)

lemma abs_sum_le (v : E d) : |∑ i, v i| ≤ ‖oneE d‖ * ‖v‖ := by
  have : ⟪oneE d, v⟫ = ∑ i, v i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [oneE, dotProduct]
  rw [← this]; exact abs_real_inner_le_norm _ _

lemma drift_sub (M : Model d) (y z : E d) :
    M.drift y - M.drift z = -mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) •
      WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p) := by
  ext i
  simp only [Model.drift, mv, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma drift_lip (M : Model d) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : E d,
    ‖M.drift y - M.drift z‖ ≤ L * ‖y - z‖ := by
  set W : E d := WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p)
  refine ⟨‖mvC M.R‖ + ‖oneE d‖ * ‖W‖, by positivity, fun y z => ?_⟩
  rw [drift_sub]
  have h1 : |max 0 (∑ i, y i) - max 0 (∑ i, z i)| ≤ ‖oneE d‖ * ‖y - z‖ := by
    refine (show |max 0 (∑ i, y i) - max 0 (∑ i, z i)| ≤ |∑ i, y i - ∑ i, z i| by
      rw [max_comm 0 (∑ i, y i), max_comm 0 (∑ i, z i)]
      exact abs_max_sub_max_le_abs _ _ _).trans ?_
    have : ∑ i, y i - ∑ i, z i = ∑ i, (y - z) i := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [this]; exact abs_sum_le _
  calc ‖-mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) • W‖
      ≤ ‖mv M.R (y - z)‖ + |max 0 (∑ i, y i) - max 0 (∑ i, z i)| * ‖W‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖mvC M.R‖ * ‖y - z‖ + ‖oneE d‖ * ‖y - z‖ * ‖W‖ := by
        gcongr
        · exact norm_mv_le _ _
    _ = (‖mvC M.R‖ + ‖oneE d‖ * ‖W‖) * ‖y - z‖ := by ring


lemma drift_lipW (M : Model d) : ∃ K : ℝ≥0, LipschitzWith K M.drift := by
  obtain ⟨L, hL, h⟩ := drift_lip M
  refine ⟨L.toNNReal, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact h y z

lemma sigma_unit (M : Model d) : IsUnit M.σ.det := by
  obtain ⟨c, hc, h⟩ := M.hell
  rw [isUnit_iff_ne_zero]
  intro h0
  have h0' : (M.σᵀ).det = 0 := by rw [Matrix.det_transpose]; exact h0
  obtain ⟨ξ, hξ, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0'
  have := h ξ
  rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero, dotProduct_zero] at this
  have hpos : 0 < ξ ⬝ᵥ ξ := by
    have hne : ξ ⬝ᵥ ξ ≠ 0 := fun h' => hξ (dotProduct_self_eq_zero.1 h')
    have hnn : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  nlinarith

end ErgX


open MeasureTheory
open scoped ENNReal NNReal

namespace ErgX
open GPhNGIDiffusion.EMError

variable {d : ℕ}

lemma int_of_lint {μ : Measure (EthierKurtz.SDEState d)} (F : EthierKurtz.SDEState d → ℝ)
    (hFm : Measurable F) (hF0 : ∀ y, 0 ≤ F y) (h : ∫⁻ y, ENNReal.ofReal (F y) ∂μ < ∞) :
    Integrable F μ :=
  ⟨hFm.aestronglyMeasurable, by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)]; exact h⟩

lemma ofReal_abs_int_le {μ : Measure (EthierKurtz.SDEState d)} (φ F : EthierKurtz.SDEState d → ℝ)
    (hφm : Measurable φ) (hFm : Measurable F) (hF0 : ∀ y, 0 ≤ F y) (hφ : ∀ y, |φ y| ≤ F y)
    (h : ∫⁻ y, ENNReal.ofReal (F y) ∂μ < ∞) :
    Integrable φ μ ∧ ENNReal.ofReal |∫ y, φ y ∂μ| ≤ ∫⁻ y, ENNReal.ofReal (F y) ∂μ := by
  have hFi := int_of_lint F hFm hF0 h
  have hφi : Integrable φ μ := hFi.mono' hφm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hφ y)
  refine ⟨hφi, ?_⟩
  calc ENNReal.ofReal |∫ y, φ y ∂μ| ≤ ENNReal.ofReal (∫ y, F y ∂μ) :=
        ENNReal.ofReal_le_ofReal ((abs_integral_le_integral_abs).trans
          (integral_mono hφi.abs hFi hφ))
    _ = ∫⁻ y, ENNReal.ofReal (F y) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)

lemma tvw_le (V : EthierKurtz.SDEState d → ℝ) (hVm : Measurable V) (hV0 : ∀ y, 0 ≤ V y)
    (μ₁ μ₂ : Measure (EthierKurtz.SDEState d)) :
    tvNormWeighted V μ₁ μ₂ ≤
      ∫⁻ y, ENNReal.ofReal (1 + V y) ∂μ₁ + ∫⁻ y, ENNReal.ofReal (1 + V y) ∂μ₂ := by
  unfold tvNormWeighted
  split_ifs with h
  · refine iSup₂_le fun φ ⟨hφm, hφ⟩ => ?_
    have hF : Measurable fun y => 1 + V y := measurable_const.add hVm
    have hF0 : ∀ y, 0 ≤ 1 + V y := fun y => by linarith [hV0 y]
    obtain ⟨-, h1⟩ := ofReal_abs_int_le (μ := μ₁) φ _ hφm hF hF0 hφ h.1
    obtain ⟨-, h2⟩ := ofReal_abs_int_le (μ := μ₂) φ _ hφm hF hF0 hφ h.2
    calc ENNReal.ofReal |∫ x, φ x ∂μ₁ - ∫ x, φ x ∂μ₂|
        ≤ ENNReal.ofReal (|∫ x, φ x ∂μ₁| + |∫ x, φ x ∂μ₂|) :=
          ENNReal.ofReal_le_ofReal (abs_sub _ _)
      _ ≤ ENNReal.ofReal |∫ x, φ x ∂μ₁| + ENNReal.ofReal |∫ x, φ x ∂μ₂| :=
          ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add h1 h2
  · rw [not_and_or, not_lt, not_lt, top_le_iff, top_le_iff] at h
    rcases h with h | h <;> simp [h]

lemma tvw_scale (W : EthierKurtz.SDEState d → ℝ) (hW0 : ∀ y, 0 ≤ W y) (β : ℝ) (hβ : 0 < β)
    (μ₁ μ₂ : Measure (EthierKurtz.SDEState d)) :
    tvNormWeighted W μ₁ μ₂ ≤
      ENNReal.ofReal (max 1 β⁻¹) * tvNormWeighted (fun y => β * W y) μ₁ μ₂ := by
  set κ := max 1 β⁻¹ with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ1
  have hκβ : β⁻¹ ≤ κ := le_max_right _ _
  have hκβ' : 1 ≤ κ * β := by
    have := mul_le_mul_of_nonneg_right hκβ hβ.le
    rwa [inv_mul_cancel₀ hβ.ne'] at this
  have hpt : ∀ y, 1 + W y ≤ κ * (1 + β * W y) := by
    intro y; have := hW0 y; nlinarith
  unfold tvNormWeighted
  by_cases h : (∫⁻ x, ENNReal.ofReal (1 + β * W x) ∂μ₁) < ∞ ∧
      (∫⁻ x, ENNReal.ofReal (1 + β * W x) ∂μ₂) < ∞
  · have hfin : ∀ μ : Measure (EthierKurtz.SDEState d),
        (∫⁻ x, ENNReal.ofReal (1 + β * W x) ∂μ) < ∞ →
        (∫⁻ x, ENNReal.ofReal (1 + W x) ∂μ) < ∞ := by
      intro μ hμ
      calc ∫⁻ x, ENNReal.ofReal (1 + W x) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal κ * ENNReal.ofReal (1 + β * W x) ∂μ := by
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_mul hκ0.le]; exact ENNReal.ofReal_le_ofReal (hpt x)
        _ = ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal (1 + β * W x) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ
    rw [if_pos ⟨hfin _ h.1, hfin _ h.2⟩, if_pos h]
    refine iSup₂_le fun φ ⟨hφm, hφ⟩ => ?_
    set ψ := fun x => φ x / κ
    have hψm : Measurable ψ := hφm.div_const _
    have hψ : ∀ x, |ψ x| ≤ 1 + β * W x := by
      intro x
      simp only [ψ, abs_div, abs_of_pos hκ0]
      rw [div_le_iff₀ hκ0]
      linarith [hφ x, hpt x]
    have e : ∀ μ : Measure (EthierKurtz.SDEState d), ∫ x, φ x ∂μ = κ * ∫ x, ψ x ∂μ := by
      intro μ
      rw [← integral_const_mul]
      congr 1; funext x; simp only [ψ]; field_simp
    rw [e μ₁, e μ₂, ← mul_sub, abs_mul, abs_of_pos hκ0, ENNReal.ofReal_mul hκ0.le]
    gcongr
    exact le_iSup₂ (f := fun (ϕ : EthierKurtz.SDEState d → ℝ)
      (_ : Measurable ϕ ∧ ∀ x, |ϕ x| ≤ 1 + β * W x) =>
        ENNReal.ofReal |∫ x, ϕ x ∂μ₁ - ∫ x, ϕ x ∂μ₂|) ψ ⟨hψm, hψ⟩
  · rw [if_neg h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ0).ne']
    exact le_top

lemma tv_le_tvw (W : EthierKurtz.SDEState d → ℝ) (hW0 : ∀ y, 0 ≤ W y)
    (μ₁ μ₂ : Measure (EthierKurtz.SDEState d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    tvNorm μ₁ μ₂ ≤ tvNormWeighted W μ₁ μ₂ := by
  unfold tvNorm tvNormWeighted
  rw [if_pos ⟨measure_lt_top _ _, measure_lt_top _ _⟩]
  split_ifs with h
  · refine iSup₂_le fun φ ⟨hφm, hφ⟩ => ?_
    exact le_iSup₂ (f := fun (ϕ : EthierKurtz.SDEState d → ℝ)
      (_ : Measurable ϕ ∧ ∀ x, |ϕ x| ≤ 1 + W x) =>
        ENNReal.ofReal |∫ x, ϕ x ∂μ₁ - ∫ x, ϕ x ∂μ₂|) φ
      ⟨hφm, fun x => (hφ x).trans (by linarith [hW0 x])⟩
  · exact le_top

lemma dW_le_tvw (V : EthierKurtz.SDEState d → ℝ) (hVm : Measurable V) (hV0 : ∀ y, 0 ≤ V y)
    (a : ℝ) (ha : 0 < a) (hcoer : ∀ y, a * ‖y‖ ^ 2 ≤ V y)
    (μ₁ μ₂ : Measure (EthierKurtz.SDEState d)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∫⁻ y, ENNReal.ofReal (V y) ∂μ₁ < ∞) (h₂ : ∫⁻ y, ENNReal.ofReal (V y) ∂μ₂ < ∞) :
    dW μ₁ μ₂ ≤ ENNReal.ofReal (max 1 a⁻¹) * tvNormWeighted V μ₁ μ₂ := by
  set κ := max 1 a⁻¹ with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ1
  have hκa : 1 ≤ κ * a := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 a⁻¹) ha.le
    rwa [inv_mul_cancel₀ ha.ne'] at this
  have hnorm : ∀ y : EthierKurtz.SDEState d, ‖y‖ ≤ κ * (1 + V y) := by
    intro y
    have h1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]
    have h2 : ‖y‖ ^ 2 ≤ κ * V y := by
      have := hcoer y
      have h3 : ‖y‖ ^ 2 ≤ κ * a * ‖y‖ ^ 2 := le_mul_of_one_le_left (by positivity) hκa
      nlinarith
    nlinarith
  have hone : ∀ μ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ →
      ∫⁻ y, ENNReal.ofReal (V y) ∂μ < ∞ → ∫⁻ y, ENNReal.ofReal (1 + V y) ∂μ < ∞ := by
    intro μ hμ hV
    calc ∫⁻ y, ENNReal.ofReal (1 + V y) ∂μ ≤ ∫⁻ y, (1 + ENNReal.ofReal (V y)) ∂μ :=
          lintegral_mono fun y => by
            rw [ENNReal.ofReal_add zero_le_one (hV0 y), ENNReal.ofReal_one]
      _ = 1 + ∫⁻ y, ENNReal.ofReal (V y) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hV⟩
  have hmom : ∀ μ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ →
      ∫⁻ y, ENNReal.ofReal (V y) ∂μ < ∞ → ∫⁻ y, ‖y‖ₑ ∂μ < ∞ := by
    intro μ hμ hV
    calc ∫⁻ y, ‖y‖ₑ ∂μ ≤ ∫⁻ y, ENNReal.ofReal κ * ENNReal.ofReal (1 + V y) ∂μ := by
          refine lintegral_mono fun y => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hκ0.le]
          exact ENNReal.ofReal_le_ofReal (hnorm y)
      _ = ENNReal.ofReal κ * ∫⁻ y, ENNReal.ofReal (1 + V y) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hone μ hμ hV)
  unfold dW tvNormWeighted
  rw [if_pos ⟨measure_lt_top _ _, measure_lt_top _ _, hmom μ₁ inferInstance h₁,
    hmom μ₂ inferInstance h₂⟩, if_pos ⟨hone μ₁ inferInstance h₁, hone μ₂ inferInstance h₂⟩]
  refine iSup₂_le fun hf hLip => ?_
  have hcont : Continuous hf := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact hLip x y
  set ψ := fun x => (hf x - hf 0) / κ
  have hψm : Measurable ψ := (hcont.measurable.sub measurable_const).div_const _
  have hψ : ∀ x, |ψ x| ≤ 1 + V x := by
    intro x
    simp only [ψ, abs_div, abs_of_pos hκ0]
    rw [div_le_iff₀ hκ0]
    have := hLip x 0
    rw [sub_zero] at this
    linarith [hnorm x]
  have hFm : Measurable fun y => 1 + V y := measurable_const.add hVm
  have hF0 : ∀ y, 0 ≤ 1 + V y := fun y => by linarith [hV0 y]
  have e : ∀ μ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ →
      ∫⁻ y, ENNReal.ofReal (V y) ∂μ < ∞ → ∫ x, hf x ∂μ = κ * ∫ x, ψ x ∂μ + hf 0 := by
    intro μ hμ hV
    have hψi := (ofReal_abs_int_le (μ := μ) ψ _ hψm hFm hF0 hψ (hone μ hμ hV)).1
    have : (fun x => hf x) = fun x => κ * ψ x + hf 0 := by
      funext x; simp only [ψ]; field_simp; ring
    rw [this, integral_add (hψi.const_mul κ) (integrable_const _), integral_const_mul,
      integral_const]
    simp
  rw [e μ₁ inferInstance h₁, e μ₂ inferInstance h₂]
  have : κ * ∫ x, ψ x ∂μ₁ + hf 0 - (κ * ∫ x, ψ x ∂μ₂ + hf 0) =
      κ * (∫ x, ψ x ∂μ₁ - ∫ x, ψ x ∂μ₂) := by ring
  rw [this, abs_mul, abs_of_pos hκ0, ENNReal.ofReal_mul hκ0.le]
  gcongr
  exact le_iSup₂ (f := fun (ϕ : EthierKurtz.SDEState d → ℝ)
    (_ : Measurable ϕ ∧ ∀ x, |ϕ x| ≤ 1 + V x) =>
      ENNReal.ofReal |∫ x, ϕ x ∂μ₁ - ∫ x, ϕ x ∂μ₂|) ψ ⟨hψm, hψ⟩

end ErgX


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ErgX
open GPhNGIDiffusion.EMError

variable {d : ℕ}

section
variable (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
  (hprob : ∀ t x, IsProbabilityMeasure (P t x)) (hmeasP : ∀ t, Measurable (P t))
  (hsg : ∀ s t x, P (s + t) x = (P s x).bind (P t))
  (W : EthierKurtz.SDEState d → ℝ) (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y) (Kc : ℝ)
  (hmom : ∀ t x, ∫⁻ y, ENNReal.ofReal (W y) ∂(P t x) ≤ ENNReal.ofReal (W x) + ENNReal.ofReal Kc)

include hprob hmeasP in
lemma bind_prob (ρ : Measure (EthierKurtz.SDEState d)) [IsProbabilityMeasure ρ] (t : ℝ≥0) :
    IsProbabilityMeasure (ρ.bind (P t)) := by
  let κ : Kernel (EthierKurtz.SDEState d) (EthierKurtz.SDEState d) := ⟨P t, hmeasP t⟩
  haveI : IsMarkovKernel κ := ⟨fun x => hprob t x⟩
  have e : ρ.bind (P t) = κ ∘ₘ ρ := rfl
  rw [e]; infer_instance

include hmeasP hWm hmom in
lemma bind_mom (ρ : Measure (EthierKurtz.SDEState d)) [IsProbabilityMeasure ρ] (t : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (W y) ∂(ρ.bind (P t)) ≤
      ∫⁻ y, ENNReal.ofReal (W y) ∂ρ + ENNReal.ofReal Kc := by
  rw [Measure.lintegral_bind (hmeasP t).aemeasurable (f := fun y => ENNReal.ofReal (W y))
    (ENNReal.measurable_ofReal.comp hWm).aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W y) ∂P t x ∂ρ
      ≤ ∫⁻ x, (ENNReal.ofReal (W x) + ENNReal.ofReal Kc) ∂ρ := lintegral_mono fun x => hmom t x
    _ = ∫⁻ y, ENNReal.ofReal (W y) ∂ρ + ENNReal.ofReal Kc := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

include hprob hmeasP hsg hWm hW0 hmom in
lemma iter_bound (T₀ : ℝ≥0) (μ : Measure (EthierKurtz.SDEState d)) [IsProbabilityMeasure μ]
    (hμ : ∀ t, μ.bind (P t) = μ) (hμW : ∫⁻ y, ENNReal.ofReal (W y) ∂μ < ∞) (β ab : ℝ)
    (hcontr : ∀ μ₁ μ₂ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ₁ →
        IsProbabilityMeasure μ₂ →
        ∫⁻ y, ENNReal.ofReal (W y) ∂μ₁ < ∞ → ∫⁻ y, ENNReal.ofReal (W y) ∂μ₂ < ∞ →
        tvNormWeighted (fun y => β * W y) (μ₁.bind (P T₀)) (μ₂.bind (P T₀)) ≤
          ENNReal.ofReal ab * tvNormWeighted (fun y => β * W y) μ₁ μ₂)
    (s : ℝ≥0) (n : ℕ) (ρ : Measure (EthierKurtz.SDEState d)) [IsProbabilityMeasure ρ]
    (hρ : ∫⁻ y, ENNReal.ofReal (W y) ∂ρ < ∞) :
    tvNormWeighted (fun y => β * W y) (ρ.bind (P (s + n * T₀))) μ ≤
      ENNReal.ofReal ab ^ n * tvNormWeighted (fun y => β * W y) (ρ.bind (P s)) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ρ.bind (P (s + (n + 1 : ℕ) * T₀)) = (ρ.bind (P (s + n * T₀))).bind (P T₀) := by
      rw [Measure.bind_bind (hmeasP _).aemeasurable (hmeasP _).aemeasurable]
      congr 1; funext x
      rw [← hsg]; congr 1; push_cast; ring
    haveI := bind_prob P hprob hmeasP ρ (s + n * T₀)
    have hm : ∫⁻ y, ENNReal.ofReal (W y) ∂(ρ.bind (P (s + n * T₀))) < ∞ :=
      lt_of_le_of_lt (bind_mom P hmeasP W hWm Kc hmom ρ _)
        (ENNReal.add_lt_top.2 ⟨hρ, ENNReal.ofReal_lt_top⟩)
    rw [e1]
    conv_lhs => rw [← hμ T₀]
    refine (hcontr _ μ inferInstance inferInstance hm hμW).trans ?_
    rw [pow_succ, mul_comm (ENNReal.ofReal ab ^ n) _, mul_assoc]
    gcongr
end

end ErgX


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ErgX
open GPhNGIDiffusion.EMError

variable {d : ℕ}

lemma ab_pow_le (ab : ℝ) (hab0 : 0 < ab) (hab1 : ab < 1) (T₀ : ℝ) (hT₀ : 0 < T₀) (t : ℝ)
    (ht : 0 ≤ t) (n : ℕ) (hn : t / T₀ < n + 1) :
    ab ^ n ≤ ab⁻¹ * Real.exp (-(-Real.log ab / T₀) * t) := by
  have hlog : Real.log ab < 0 := Real.log_neg hab0 hab1
  rw [← Real.exp_log (pow_pos hab0 n), ← Real.exp_log (inv_pos.2 hab0), ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow, Real.log_inv]
  have h1 : (t / T₀ - 1) * Real.log ab ≥ (n : ℝ) * Real.log ab := by
    have : t / T₀ - 1 < n := by linarith
    nlinarith
  have h2 : -(-Real.log ab / T₀) * t = t / T₀ * Real.log ab := by field_simp
  rw [h2]; nlinarith

/-- the core estimate: exponential convergence in `‖·‖_{TV, V^ℓ}` -/
theorem erg_core (M : Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : IsInvariantMeasure P μ)
    (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ) (hV : IsLyapunovFn M V c₁ c₁')
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ν : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure ν →
        ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂ν < ∞ → ∀ t : ℝ≥0,
          tvNormWeighted (fun y => V y ^ ℓ) (dualAction P t ν) μ ≤
            ENNReal.ofReal (C * (1 + ∫ y, V y ^ ℓ ∂ν) * Real.exp (-c * t)) := by
  obtain ⟨K, hK⟩ := drift_lipW M
  obtain ⟨hprob, hmeasP, hsg⟩ := transition_markov M.drift K hK M.σ P hP
  obtain ⟨T₀, hT₀, hminor⟩ := transition_minorization M.drift K hK M.σ (sigma_unit M) P hP
  obtain ⟨cℓ, hcℓ, -, hmomP, hμmom, -⟩ := lemma_A_1_moments M P hP μ hμ V c₁ c₁' hV ℓ hℓ
  obtain ⟨hC2, hV0, ⟨a, A, Bc, ha, hA, hBc, hab⟩, -, hc₁, -, -⟩ := hV
  haveI : IsProbabilityMeasure μ := hμ.1
  have hμinv : ∀ t, μ.bind (P t) = μ := hμ.2
  set W : EthierKurtz.SDEState d → ℝ := fun y => V y ^ ℓ with hWdef
  have hWm : Measurable W := (hC2.continuous.pow ℓ).measurable
  have hW0 : ∀ y, 0 ≤ W y := fun y => pow_nonneg (hV0 y) ℓ
  set Kc := cℓ / c₁ with hKcdef
  have hKc : 0 < Kc := div_pos hcℓ hc₁
  have hmom : ∀ t x, ∫⁻ y, ENNReal.ofReal (W y) ∂(P t x) ≤
      ENNReal.ofReal (W x) + ENNReal.ofReal Kc := by
    intro t x
    refine (hmomP x t).trans (le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le)
    have he : Real.exp (-c₁ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [t.2])
    have he0 := Real.exp_pos (-c₁ * t)
    have h1 : Real.exp (-c₁ * t) * V x ^ ℓ ≤ V x ^ ℓ := by
      have := hW0 x; nlinarith
    have h2 : cℓ * (1 - Real.exp (-c₁ * t)) / c₁ ≤ cℓ / c₁ := by
      apply div_le_div_of_nonneg_right _ hc₁.le; nlinarith
    simp only [hWdef, hKcdef]; linarith
  -- Lyapunov condition for the skeleton
  set γ := Real.exp (-c₁ * T₀) with hγdef
  have hγ0 : 0 ≤ γ := (Real.exp_pos _).le
  have hT₀r : (0 : ℝ) < T₀ := hT₀
  have hγ1 : γ < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hLyap : ∀ x, ∫⁻ y, ENNReal.ofReal (W y) ∂(P T₀ x) ≤ ENNReal.ofReal (γ * W x + Kc) := by
    intro x
    refine (hmomP x T₀).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : cℓ * (1 - γ) / c₁ ≤ cℓ / c₁ := by
      apply div_le_div_of_nonneg_right _ hc₁.le; nlinarith
    simp only [hWdef, hKcdef, hγdef] at h2 ⊢; linarith
  -- minorization on the sublevel set `{W ≤ R}`
  set R := 2 * Kc / (1 - γ) + 1 with hRdef
  have hR : 2 * Kc / (1 - γ) < R := by linarith
  set r := Real.sqrt (max 1 R / a)
  have hcoer : ∀ y, W y ≤ R → ‖y‖ ≤ r := by
    intro y hy
    have hVle : V y ≤ max 1 R := by
      by_cases h1 : V y ≤ 1
      · exact le_max_of_le_left h1
      · push Not at h1
        exact le_max_of_le_right ((le_self_pow₀ h1.le (by omega)).trans hy)
    have h2 : ‖y‖ ^ 2 ≤ max 1 R / a := by
      rw [le_div_iff₀ ha]; nlinarith [(hab y).1]
    have := Real.abs_le_sqrt h2
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  obtain ⟨α', hα', ν₀, hν₀, hmin₀⟩ := hminor r
  set α := min α' 1
  have hα : 0 < α := lt_min hα' one_pos
  have hα1 : α ≤ 1 := min_le_right _ _
  have hmin : ∀ x, W x ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν₀ A ≤ P T₀ x A :=
    fun x hx A hA => le_trans (by gcongr; exact min_le_left _ _) (hmin₀ x (hcoer x hx) A hA)
  -- Harris' theorem for the skeleton
  obtain ⟨β, ab, hβ, hab0, hab1, hcontr⟩ := harris_weighted_tv (P T₀) (hmeasP T₀) (hprob T₀) W hWm
    hW0 γ Kc hγ0 hγ1 hKc hLyap R hR α hα hα1 ν₀ hν₀ hmin
  -- constants
  set κ := max 1 β⁻¹ with hκ
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set C0 := 2 + β + 2 * β * Kc with hC0
  have hC00 : 0 < C0 := by positivity
  refine ⟨κ * ab⁻¹ * C0, -Real.log ab / T₀, by positivity,
    div_pos (neg_pos.2 (Real.log_neg hab0 hab1)) hT₀r, fun ν hν hνW t => ?_⟩
  have hμW : ∫⁻ y, ENNReal.ofReal (W y) ∂μ ≤ ENNReal.ofReal Kc := hμmom
  have hμW' : ∫⁻ y, ENNReal.ofReal (W y) ∂μ < ∞ := lt_of_le_of_lt hμW ENNReal.ofReal_lt_top
  -- decompose `t = s + n T₀`
  set n := ⌊(t : ℝ) / T₀⌋₊ with hn
  have hnt : (n : ℝ) * T₀ ≤ t := by
    have := Nat.floor_le (div_nonneg t.2 hT₀r.le)
    rwa [le_div_iff₀ hT₀r] at this
  have hnt' : (t : ℝ) / T₀ < n + 1 := Nat.lt_floor_add_one _
  set s : ℝ≥0 := t - n * T₀ with hs
  have hts : t = s + n * T₀ := by
    rw [hs, tsub_add_cancel_of_le]
    rw [← NNReal.coe_le_coe]; push_cast; exact hnt
  have hdual : dualAction P t ν = ν.bind (P (s + n * T₀)) := by rw [hts]; rfl
  rw [hdual]
  have hit := iter_bound P hprob hmeasP hsg W hWm hW0 Kc hmom T₀ μ hμinv hμW' β ab
    hcontr s n ν hνW
  have hsc := tvw_scale W hW0 β hβ (ν.bind (P (s + n * T₀))) μ
  haveI := bind_prob P hprob hmeasP ν s
  -- the initial distance
  have hone : ∀ ρ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure ρ →
      ∫⁻ y, ENNReal.ofReal (1 + β * W y) ∂ρ ≤ 1 + ENNReal.ofReal β * ∫⁻ y, ENNReal.ofReal (W y) ∂ρ := by
    intro ρ hρ
    calc ∫⁻ y, ENNReal.ofReal (1 + β * W y) ∂ρ
        ≤ ∫⁻ y, (1 + ENNReal.ofReal β * ENNReal.ofReal (W y)) ∂ρ := lintegral_mono fun y => by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hβ.le (hW0 y)), ENNReal.ofReal_one,
            ENNReal.ofReal_mul hβ.le]
      _ = 1 + ENNReal.ofReal β * ∫⁻ y, ENNReal.ofReal (W y) ∂ρ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hνi : Integrable W ν := int_of_lint W hWm hW0 hνW
  have hνeq : ∫⁻ y, ENNReal.ofReal (W y) ∂ν = ENNReal.ofReal (∫ y, W y ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hνi (ae_of_all _ hW0)).symm
  have hI0 : 0 ≤ ∫ y, W y ∂ν := integral_nonneg hW0
  have hinit : tvNormWeighted (fun y => β * W y) (ν.bind (P s)) μ ≤
      ENNReal.ofReal (C0 * (1 + ∫ y, W y ∂ν)) := by
    refine (tvw_le _ (hWm.const_mul β) (fun y => mul_nonneg hβ.le (hW0 y)) _ _).trans ?_
    refine (add_le_add (hone _ inferInstance) (hone μ inferInstance)).trans ?_
    have h1 := bind_mom P hmeasP W hWm Kc hmom ν s
    rw [hνeq] at h1
    calc 1 + ENNReal.ofReal β * ∫⁻ y, ENNReal.ofReal (W y) ∂(ν.bind (P s)) +
          (1 + ENNReal.ofReal β * ∫⁻ y, ENNReal.ofReal (W y) ∂μ)
        ≤ 1 + ENNReal.ofReal β * (ENNReal.ofReal (∫ y, W y ∂ν) + ENNReal.ofReal Kc) +
          (1 + ENNReal.ofReal β * ENNReal.ofReal Kc) := by gcongr
      _ = ENNReal.ofReal (2 + β * (∫ y, W y ∂ν) + 2 * β * Kc) := by
          rw [← ENNReal.ofReal_add hI0 hKc.le, ← ENNReal.ofReal_mul hβ.le,
            ← ENNReal.ofReal_mul hβ.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
              (by positivity), ← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C0 * (1 + ∫ y, W y ∂ν)) := by
          apply ENNReal.ofReal_le_ofReal; rw [hC0]
          nlinarith [mul_nonneg hβ.le hI0, mul_nonneg (mul_nonneg hβ.le hKc.le) hI0]
  have hpow := ab_pow_le ab hab0 hab1 T₀ hT₀r t t.2 n hnt'
  calc tvNormWeighted W (ν.bind (P (s + n * T₀))) μ
      ≤ ENNReal.ofReal κ * tvNormWeighted (fun y => β * W y) (ν.bind (P (s + n * T₀))) μ := hsc
    _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal ab ^ n * ENNReal.ofReal (C0 * (1 + ∫ y, W y ∂ν))) := by
        gcongr; exact hit.trans (by gcongr)
    _ = ENNReal.ofReal (κ * (ab ^ n * (C0 * (1 + ∫ y, W y ∂ν)))) := by
        rw [← ENNReal.ofReal_pow hab0.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hκ0.le]
    _ ≤ ENNReal.ofReal (κ * ab⁻¹ * C0 * (1 + ∫ y, W y ∂ν) * Real.exp (-(-Real.log ab / T₀) * t)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : 0 ≤ C0 * (1 + ∫ y, W y ∂ν) := by positivity
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow h1) hκ0.le
        calc κ * (ab ^ n * (C0 * (1 + ∫ y, W y ∂ν)))
            ≤ κ * (ab⁻¹ * Real.exp (-(-Real.log ab / T₀) * t) * (C0 * (1 + ∫ y, W y ∂ν))) := this
          _ = _ := by ring

end ErgX


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open ErgX GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} (M : GPhNGIDiffusion.EMError.Model d)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : GPhNGIDiffusion.EMError.IsTransitionFunction M.drift M.σ P)
    (μ : Measure (EthierKurtz.SDEState d)) (hμ : GPhNGIDiffusion.EMError.IsInvariantMeasure P μ)
    (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ) (hV : GPhNGIDiffusion.EMError.IsLyapunovFn M V c₁ c₁')
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ν : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure ν →
        ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂ν < ∞ → ∀ t : ℝ≥0,
          GPhNGIDiffusion.EMError.dW (GPhNGIDiffusion.EMError.dualAction P t ν) μ ≤
              ENNReal.ofReal (C * (1 + ∫ y, V y ∂ν) * Real.exp (-c * t)) ∧
          GPhNGIDiffusion.EMError.tvNorm (GPhNGIDiffusion.EMError.dualAction P t ν) μ ≤
              GPhNGIDiffusion.EMError.tvNormWeighted (fun y => V y ^ ℓ)
                (GPhNGIDiffusion.EMError.dualAction P t ν) μ ∧
          GPhNGIDiffusion.EMError.tvNormWeighted (fun y => V y ^ ℓ)
                (GPhNGIDiffusion.EMError.dualAction P t ν) μ ≤
              ENNReal.ofReal (C * (1 + ∫ y, V y ^ ℓ ∂ν) * Real.exp (-c * t)) := by
  open GPhNGIDiffusion.EMError in
  obtain ⟨C₁, e₁, hC₁, he₁, hcore₁⟩ := erg_core M P hP μ hμ V c₁ c₁' hV ℓ hℓ
  obtain ⟨C₂, c₂, hC₂, hc₂, hcore₂⟩ := erg_core M P hP μ hμ V c₁ c₁' hV 1 le_rfl
  obtain ⟨K, hK⟩ := drift_lipW M
  obtain ⟨hprob, hmeasP, -⟩ := transition_markov M.drift K hK M.σ P hP
  obtain ⟨cv, hcv, -, hmomV, hμmomV, -⟩ := lemma_A_1_moments M P hP μ hμ V c₁ c₁' hV 1 le_rfl
  obtain ⟨hC2, hV0, ⟨a, A, Bc, ha, hA, hBc, hab⟩, -, hc₁, -, -⟩ := hV
  haveI : IsProbabilityMeasure μ := hμ.1
  have hVm : Measurable V := hC2.continuous.measurable
  set κ := max 1 a⁻¹ with hκ
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨max C₁ (κ * C₂), min e₁ c₂, lt_of_lt_of_le hC₁ (le_max_left _ _), lt_min he₁ hc₂,
    fun ν hν hνW t => ?_⟩
  haveI : IsProbabilityMeasure (dualAction P t ν) := ErgX.bind_prob P hprob hmeasP ν t
  have hVle : ∀ y, V y ≤ 1 + V y ^ ℓ := by
    intro y
    by_cases h1 : V y ≤ 1
    · linarith [pow_nonneg (hV0 y) ℓ]
    · push Not at h1; linarith [le_self_pow₀ h1.le (by omega : ℓ ≠ 0)]
  have hνV : ∫⁻ y, ENNReal.ofReal (V y) ∂ν < ∞ := by
    calc ∫⁻ y, ENNReal.ofReal (V y) ∂ν ≤ ∫⁻ y, (1 + ENNReal.ofReal (V y ^ ℓ)) ∂ν :=
          lintegral_mono fun y => by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (pow_nonneg (hV0 y) ℓ)]
            exact ENNReal.ofReal_le_ofReal (hVle y)
      _ = 1 + ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂ν := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hνW⟩
  have hνV1 : ∫⁻ y, ENNReal.ofReal (V y ^ 1) ∂ν < ∞ := by simpa using hνV
  -- moments of `P*_t ν` and `μ` for `V`
  have hmomV' : ∀ t x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P t x) ≤
      ENNReal.ofReal (V x) + ENNReal.ofReal (cv / c₁) := by
    intro t x
    have := hmomV x t
    simp only [pow_one] at this
    refine this.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le)
    have he : Real.exp (-c₁ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [t.2])
    have he0 := Real.exp_pos (-c₁ * t)
    have h1 : Real.exp (-c₁ * t) * V x ≤ V x := by have := hV0 x; nlinarith
    have h2 : cv * (1 - Real.exp (-c₁ * t)) / c₁ ≤ cv / c₁ := by
      apply div_le_div_of_nonneg_right _ hc₁.le; nlinarith
    linarith
  have hνtV : ∫⁻ y, ENNReal.ofReal (V y) ∂(dualAction P t ν) < ∞ :=
    lt_of_le_of_lt (ErgX.bind_mom P hmeasP V hVm (cv / c₁) hmomV' ν t)
      (ENNReal.add_lt_top.2 ⟨hνV, ENNReal.ofReal_lt_top⟩)
  have hμV : ∫⁻ y, ENNReal.ofReal (V y) ∂μ < ∞ := by
    have := hμmomV; simp only [pow_one] at this
    exact lt_of_le_of_lt this ENNReal.ofReal_lt_top
  have hexp₁ : Real.exp (-e₁ * t) ≤ Real.exp (-(min e₁ c₂) * t) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left e₁ c₂, t.2])
  have hexp₂ : Real.exp (-c₂ * t) ≤ Real.exp (-(min e₁ c₂) * t) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right e₁ c₂, t.2])
  have hI₀ : 0 ≤ ∫ y, V y ^ ℓ ∂ν := integral_nonneg fun y => pow_nonneg (hV0 y) ℓ
  have hI₁ : 0 ≤ ∫ y, V y ∂ν := integral_nonneg hV0
  refine ⟨?_, tv_le_tvw _ (fun y => pow_nonneg (hV0 y) ℓ) _ _, ?_⟩
  · refine (dW_le_tvw V hVm hV0 a ha (fun y => (hab y).1) _ μ hνtV hμV).trans ?_
    have h2 := hcore₂ ν hν hνV1 t
    simp only [pow_one] at h2
    refine (mul_le_mul_of_nonneg_left h2 bot_le).trans ?_
    rw [← ENNReal.ofReal_mul hκ0.le]
    apply ENNReal.ofReal_le_ofReal
    have h3 : 0 ≤ (1 + ∫ y, V y ∂ν) := by linarith
    calc κ * (C₂ * (1 + ∫ y, V y ∂ν) * Real.exp (-c₂ * t))
        = (κ * C₂) * (1 + ∫ y, V y ∂ν) * Real.exp (-c₂ * t) := by ring
      _ ≤ max C₁ (κ * C₂) * (1 + ∫ y, V y ∂ν) * Real.exp (-(min e₁ c₂) * t) := by
          gcongr
          exact le_max_right _ _
  · refine (hcore₁ ν hν hνW t).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
