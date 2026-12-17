-- Prove2me | solution 1 for WitnessExpansion.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T12:00:42.851047+00:00
-- url     : https://prove2.me/submissions/6bddb03d-eb7e-40d7-a5e6-9e16076125e3

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

open scoped MatrixOrder in
theorem trace_mul_nonneg_aux {D : Type} [Fintype D] [DecidableEq D] {A ρ : Matrix D D ℂ}
    (hA : A.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (A * ρ).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have h1 : (A * (star B * B)).trace = (B * A * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm A, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem re_trace_le_specNorm {D : Type} [Fintype D] [DecidableEq D] {W ρ : Matrix D D ℂ}
    (hW : W.IsHermitian) (hρ : IsState ρ) :
    (W * ρ).trace.re ≤ specNorm W := by
  have hA : (((specNorm W : ℝ) : ℂ) • (1 : Matrix D D ℂ) - W).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · have := hW.eq
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, this]
      simp
    · intro x
      set x' : EuclideanSpace ℂ D := WithLp.toLp 2 x with hx'
      have hq : star x ⬝ᵥ (W *ᵥ x) = inner ℂ x' (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x') := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [hx', dotProduct_comm]
      have hn : star x ⬝ᵥ x = ((‖x'‖ ^ 2 : ℝ) : ℂ) := by
        have := EuclideanSpace.inner_eq_star_dotProduct x' x'
        rw [inner_self_eq_norm_sq_to_K] at this
        simp [hx'] at this ⊢
        rw [this, dotProduct_comm]
      have hle : ‖inner ℂ x' (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x')‖ ≤ specNorm W * ‖x'‖ ^ 2 := by
        calc _ ≤ ‖x'‖ * ‖Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x'‖ := norm_inner_le_norm _ _
          _ ≤ ‖x'‖ * (specNorm W * ‖x'‖) := by
            gcongr; exact (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W).le_opNorm x'
          _ = _ := by ring
      have hT : IsSelfAdjoint (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) := by
        have : star W = W := hW.eq
        have h2 := map_star (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)) W
        rw [this] at h2
        exact h2.symm
      have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)
      have hc := hsym.conj_inner_sym x' x'
      have hq2 : (starRingEnd ℂ) (star x ⬝ᵥ (W *ᵥ x)) = star x ⬝ᵥ (W *ᵥ x) := by
        rw [hq, inner_conj_symm]
        exact (by simpa using hc : inner ℂ x' ((Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) x') = inner ℂ ((Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) x') x').symm
      have him := Complex.conj_eq_iff_im.mp hq2
      have hre : (star x ⬝ᵥ (W *ᵥ x)).re ≤ specNorm W * ‖x'‖ ^ 2 :=
        (Complex.re_le_norm _).trans (hq ▸ hle)
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hn]
      rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.nonneg_iff]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, him]
      constructor
      · linarith
      · simp
  have := trace_mul_nonneg_aux hA hρ.1
  have h2 : ((((specNorm W : ℝ) : ℂ) • (1 : Matrix D D ℂ) - W) * ρ).trace.re = specNorm W - (W*ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, hρ.2]
    simp
  linarith



theorem abs_re_trace_le {D : Type} [Fintype D] [DecidableEq D] {W ρ : Matrix D D ℂ}
    (hW : W.IsHermitian) (hρ : IsState ρ) :
    |(W * ρ).trace.re| ≤ specNorm W := by
  rw [abs_le]
  refine ⟨?_, re_trace_le_specNorm hW hρ⟩
  have h := re_trace_le_specNorm (W := -W) (by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_neg, hW.eq]) hρ
  have h2 : specNorm (-W) = specNorm W := by
    unfold specNorm; rw [map_neg, norm_neg]
  rw [h2, Matrix.neg_mul, Matrix.trace_neg] at h
  simp at h
  linarith

theorem specNorm_pos {D : Type} [Fintype D] [DecidableEq D] {W : Matrix D D ℂ} (hW : W ≠ 0) :
    0 < specNorm W := by
  unfold specNorm
  refine norm_pos_iff.mpr ?_
  intro h
  apply hW
  exact (map_eq_zero_iff _ (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)).injective).mp h

namespace WitnessEnsemble
variable {D : Type} [Fintype D] [DecidableEq D] {F : Set (Matrix D D ℂ)} (E : WitnessEnsemble D F)

theorem W_ne (m : E.Ω) : E.W m ≠ 0 := by
  obtain ⟨ρ, -, -, h⟩ := E.detects m
  intro h0
  rw [h0] at h
  simp at h

theorem fval_eq {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    E.fval ρ m = 1 - (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by
  unfold fval stdW standardize
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, hρ.2, Matrix.smul_mul, Matrix.trace_smul]
  simp

theorem fval_gt {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    1 < E.fval ρ m ↔ (E.W m * ρ).trace.re < 0 := by
  have hp := specNorm_pos (E.W_ne m)
  rw [E.fval_eq hρ]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : 0 ≤ (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by positivity
    linarith
  · intro h
    have : (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hp) h
    linarith

theorem fval_bounds {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    0 ≤ E.fval ρ m ∧ E.fval ρ m ≤ 2 := by
  have hp := specNorm_pos (E.W_ne m)
  have h := abs_re_trace_le (E.hermitian_W m) hρ
  rw [abs_le] at h
  rw [E.fval_eq hρ]
  have h1 : (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re ≤ 1 := by
    calc _ ≤ (specNorm (E.W m))⁻¹ * specNorm (E.W m) := by gcongr; exact h.2
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h2 : -1 ≤ (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by
    calc (-1:ℝ) = (specNorm (E.W m))⁻¹ * (-specNorm (E.W m)) := by field_simp
      _ ≤ _ := by gcongr; exact h.1
  constructor <;> linarith

theorem fval_free_le {σ : Matrix D D ℂ} (hσ : σ ∈ F) (hs : IsState σ) (m : E.Ω) :
    E.fval σ m ≤ 1 := by
  by_contra h
  push_neg at h
  have := (E.fval_gt hs m).mp h
  have := E.nonneg_free m σ hσ
  linarith


theorem measurable_specNorm_W (hm : ∀ i j, @Measurable E.Ω ℂ E.mΩ _ (fun m => E.W m i j)) :
    @Measurable E.Ω ℝ E.mΩ _ (fun m => specNorm (E.W m)) := by
  letI := E.mΩ
  have hc : Continuous (fun A : D → D → ℂ => specNorm (A : Matrix D D ℂ)) := by
    unfold specNorm
    have : Continuous (fun A : Matrix D D ℂ => Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) A) :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
    exact continuous_norm.comp this
  have hmeas : Measurable (fun m => (fun i j => E.W m i j : D → D → ℂ)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hm i j
  exact hc.measurable.comp hmeas

end WitnessEnsemble

section generic
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}

theorem gen_integrable (hm : Measurable f) (h0 : ∀ m, 0 ≤ f m) (h2 : ∀ m, f m ≤ 2) (α : ℝ)
    (hα : 0 ≤ α) : Integrable (fun m => f m ^ α) μ := by
  refine Integrable.of_bound (C := (2:ℝ) ^ α) (hm.pow_const α).aestronglyMeasurable ?_
  refine Eventually.of_forall fun m => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h0 m) _)]
  exact Real.rpow_le_rpow (h0 m) (h2 m) hα

theorem gen_mono (hm : Measurable f) (h0 : ∀ m, 0 ≤ f m) (h2 : ∀ m, f m ≤ 2) {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) :
    (∫ m, f m ^ p ∂μ) ^ p⁻¹ ≤ (∫ m, f m ^ q ∂μ) ^ q⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr : 1 ≤ q / p := (one_le_div hp0).mpr hpq
  have hI0 : 0 ≤ ∫ m, f m ^ p ∂μ := integral_nonneg fun m => Real.rpow_nonneg (h0 m) _
  have hcomp : ∀ m, (f m ^ p) ^ (q / p) = f m ^ q := fun m => by
    rw [← Real.rpow_mul (h0 m)]; congr 1; field_simp
  have hj := (convexOn_rpow hr).map_integral_le (μ := μ) (f := fun m => f m ^ p)
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))) isClosed_Ici
    (Eventually.of_forall fun m => Real.rpow_nonneg (h0 m) _)
    (gen_integrable hm h0 h2 p hp0.le) (by
      have : (fun x : ℝ => x ^ (q / p)) ∘ (fun m => f m ^ p) = fun m => f m ^ q := funext hcomp
      rw [this]; exact gen_integrable hm h0 h2 q hq0.le)
  simp only [hcomp] at hj
  have h1 : ((∫ m, f m ^ p ∂μ) ^ (q / p)) ^ q⁻¹ ≤ (∫ m, f m ^ q ∂μ) ^ q⁻¹ :=
    Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) hj (inv_nonneg.mpr hq0.le)
  have h3 : ((∫ m, f m ^ p ∂μ) ^ (q / p)) ^ q⁻¹ = (∫ m, f m ^ p ∂μ) ^ p⁻¹ := by
    rw [← Real.rpow_mul hI0]; congr 1; field_simp
  rwa [h3] at h1

theorem gen_essSup_nonneg (h0 : ∀ m, 0 ≤ f m) (h2 : ∀ m, f m ≤ 2) : 0 ≤ essSup f μ := by
  unfold essSup
  exact le_limsup_of_le (isBoundedUnder_of ⟨2, h2⟩) (fun b hb => by obtain ⟨m, hm⟩ := hb.exists; exact (h0 m).trans hm)

theorem gen_le_essSup (h0 : ∀ m, 0 ≤ f m) (h2 : ∀ m, f m ≤ 2) (m' : Ω → ℝ) : True := trivial

theorem gen_ae_le (h0 : ∀ m, 0 ≤ f m) (h2 : ∀ m, f m ≤ 2) : ∀ᵐ m ∂μ, f m ≤ essSup f μ :=
  ae_le_essSup (isBoundedUnder_of ⟨2, h2⟩)

theorem gen_lp_le (hm : Measurable f) (h0 : ∀ m, 0 ≤ f m) (h2 : ∀ m, f m ≤ 2) {α : ℝ}
    (hα : 1 ≤ α) : (∫ m, f m ^ α ∂μ) ^ α⁻¹ ≤ essSup f μ := by
  have hα0 : 0 < α := by linarith
  have hM := gen_essSup_nonneg (μ := μ) h0 h2
  have hae := gen_ae_le (μ := μ) h0 h2
  have : ∫ m, f m ^ α ∂μ ≤ (essSup f μ) ^ α := by
    calc ∫ m, f m ^ α ∂μ ≤ ∫ _m, (essSup f μ) ^ α ∂μ := by
          refine integral_mono_ae (gen_integrable hm h0 h2 α hα0.le) (integrable_const _) ?_
          filter_upwards [hae] with m hm'
          exact Real.rpow_le_rpow (h0 m) hm' hα0.le
      _ = _ := by simp
  calc (∫ m, f m ^ α ∂μ) ^ α⁻¹ ≤ ((essSup f μ) ^ α) ^ α⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun m => Real.rpow_nonneg (h0 m) _) this
          (inv_nonneg.mpr hα0.le)
    _ = _ := Real.rpow_rpow_inv hM hα0.ne'

theorem gen_tendsto (hm : Measurable f) (h0 : ∀ m, 0 ≤ f m) (h2 : ∀ m, f m ≤ 2) :
    Tendsto (fun α : ℝ => (∫ m, f m ^ α ∂μ) ^ α⁻¹) atTop (𝓝 (essSup f μ)) := by
  rw [tendsto_order]
  have hM := gen_essSup_nonneg (μ := μ) h0 h2
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · refine Eventually.of_forall fun α => lt_of_lt_of_le ha0 ?_
      exact Real.rpow_nonneg (integral_nonneg fun m => Real.rpow_nonneg (h0 m) _) _
    · obtain ⟨a', haa', ha'M⟩ := exists_between ha
      have ha'0 : 0 < a' := lt_of_le_of_lt ha0 haa'
      have hpos : μ {m | a' ≤ f m} ≠ 0 := by
        intro hz
        have hae : ∀ᵐ m ∂μ, f m ≤ a' := by
          have : ∀ᵐ m ∂μ, m ∉ {m | a' ≤ f m} := measure_eq_zero_iff_ae_notMem.mp hz
          filter_upwards [this] with m hm'
          simp only [Set.mem_setOf_eq, not_le] at hm'
          exact hm'.le
        have : essSup f μ ≤ a' := by
          unfold essSup
          exact limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
            (isBoundedUnder_of ⟨0, h0⟩)) hae
        linarith
      set δ : ℝ := μ.real {m | a' ≤ f m} with hδ
      have hδ0 : 0 < δ := ENNReal.toReal_pos hpos (measure_ne_top _ _)
      have ht : Tendsto (fun α : ℝ => a' * δ ^ α⁻¹) atTop (𝓝 (a' * 1)) := by
        refine Tendsto.const_mul _ ?_
        have h1 : ContinuousAt (fun x : ℝ => δ ^ x) 0 := Real.continuousAt_const_rpow hδ0.ne'
        have h2' := h1.tendsto.comp tendsto_inv_atTop_zero
        simpa [Function.comp_def] using h2'
      rw [mul_one] at ht
      filter_upwards [ht.eventually (lt_mem_nhds haa'), eventually_ge_atTop 1] with α hα1 hα
      refine lt_of_lt_of_le hα1 ?_
      have hα0 : 0 < α := by linarith
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (f := fun m => f m ^ α) (Eventually.of_forall fun m => Real.rpow_nonneg (h0 m) _)
        (gen_integrable hm h0 h2 α hα0.le) (a' ^ α)
      have hsub : {m | a' ≤ f m} ⊆ {m | a' ^ α ≤ f m ^ α} := fun m hm' =>
        Real.rpow_le_rpow ha'0.le hm' hα0.le
      have hmk2 : a' ^ α * δ ≤ ∫ m, f m ^ α ∂μ :=
        le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.rpow_nonneg ha'0.le _)) hmk
      calc a' * δ ^ α⁻¹ = (a' ^ α * δ) ^ α⁻¹ := by
            rw [Real.mul_rpow (Real.rpow_nonneg ha'0.le _) hδ0.le, Real.rpow_rpow_inv ha'0.le hα0.ne']
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hmk2 (inv_nonneg.mpr hα0.le)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with α hα
    exact lt_of_le_of_lt (gen_lp_le hm h0 h2 hα) hb
end generic

namespace WitnessEnsemble
variable {D : Type} [Fintype D] [DecidableEq D] {F : Set (Matrix D D ℂ)} (E : WitnessEnsemble D F)

theorem fval_meas {ρ : Matrix D D ℂ} (hρ : IsState ρ) :
    @Measurable E.Ω ℝ E.mΩ _ (E.fval ρ) := by
  letI := E.mΩ
  have h1 : Measurable (fun m => specNorm (E.W m)) := E.measurable_specNorm_W E.measurable_W
  have h2 : Measurable (fun m => (E.W m * ρ).trace.re) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact Complex.measurable_re.comp ((E.measurable_W i j).mul_const _)
  have : E.fval ρ = fun m => 1 - (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re :=
    funext fun m => E.fval_eq hρ m
  rw [this]
  exact measurable_const.sub (h1.inv.mul h2)

theorem lp_ge {ρ : Matrix D D ℂ} (hρ : IsState ρ) (α : ℝ) : 0 ≤ E.lpNorm α ρ := by
  unfold lpNorm
  letI := E.mΩ
  haveI := E.isProb
  exact Real.rpow_nonneg (integral_nonneg fun m => Real.rpow_nonneg (E.fval_bounds hρ m).1 _) _

theorem lp_le_linf {ρ : Matrix D D ℂ} (hρ : IsState ρ) {α : ℝ} (hα : 1 ≤ α) :
    E.lpNorm α ρ ≤ E.linfNorm ρ := by
  letI := E.mΩ
  haveI := E.isProb
  exact gen_lp_le (μ := E.μ) (E.fval_meas hρ) (fun m => (E.fval_bounds hρ m).1)
    (fun m => (E.fval_bounds hρ m).2) hα

theorem linf_ge {ρ : Matrix D D ℂ} (hρ : IsState ρ) : 0 ≤ E.linfNorm ρ := by
  letI := E.mΩ
  haveI := E.isProb
  exact gen_essSup_nonneg (μ := E.μ) (fun m => (E.fval_bounds hρ m).1)
    (fun m => (E.fval_bounds hρ m).2)

theorem linf_free_le {σ : Matrix D D ℂ} (hσ : σ ∈ F) (hs : IsState σ) : E.linfNorm σ ≤ 1 := by
  letI := E.mΩ
  haveI := E.isProb
  unfold linfNorm essSup
  apply limsup_le_of_le
  · exact IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of ⟨0, fun m => (E.fval_bounds hs m).1⟩)
  · exact Eventually.of_forall fun m => E.fval_free_le hσ hs m

theorem lp_mono {ρ : Matrix D D ℂ} (hρ : IsState ρ) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    E.lpNorm p ρ ≤ E.lpNorm q ρ := by
  letI := E.mΩ
  haveI := E.isProb
  exact gen_mono (μ := E.μ) (E.fval_meas hρ) (fun m => (E.fval_bounds hρ m).1)
    (fun m => (E.fval_bounds hρ m).2) hp hpq

theorem lp_tendsto {ρ : Matrix D D ℂ} (hρ : IsState ρ) :
    Tendsto (fun α => E.lpNorm α ρ) atTop (𝓝 (E.linfNorm ρ)) := by
  letI := E.mΩ
  haveI := E.isProb
  exact gen_tendsto (μ := E.μ) (E.fval_meas hρ) (fun m => (E.fval_bounds hρ m).1)
    (fun m => (E.fval_bounds hρ m).2)

theorem lp_bdd (hF : F ⊆ States D) {α : ℝ} (hα : 1 ≤ α) :
    BddAbove ((fun σ => E.lpNorm α σ) '' F) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact (E.lp_le_linf (hF hσ) hα).trans (E.linf_free_le hσ (hF hσ))

theorem linf_bdd (hF : F ⊆ States D) : BddAbove ((fun σ => E.linfNorm σ) '' F) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact E.linf_free_le hσ (hF hσ)

theorem thr_le_linf (hF : F ⊆ States D) (hFne : F.Nonempty) {α : ℝ} (hα : 1 ≤ α) :
    E.threshold α ≤ E.thresholdInf := by
  apply csSup_le (hFne.image _)
  rintro _ ⟨σ, hσ, rfl⟩
  exact (E.lp_le_linf (hF hσ) hα).trans (le_csSup (E.linf_bdd hF) ⟨σ, hσ, rfl⟩)

end WitnessEnsemble

theorem main {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (E : WitnessEnsemble D F) :
    (∀ α : ℝ, 1 ≤ α → E.detected α ∩ F = ∅ ∧ 0 ≤ E.threshold α ∧ E.threshold α ≤ 1) ∧
    (E.detectedInf ∩ F = ∅ ∧ 0 ≤ E.thresholdInf ∧ E.thresholdInf ≤ 1) ∧
    (∀ ρ : Matrix D D ℂ, IsState ρ →
      MonotoneOn (fun α => E.lpNorm α ρ) (Set.Ici 1) ∧
      Tendsto (fun α => E.lpNorm α ρ) atTop (𝓝 (E.linfNorm ρ))) ∧
    (MonotoneOn E.threshold (Set.Ici 1) ∧ Tendsto E.threshold atTop (𝓝 E.thresholdInf)) := by
  obtain ⟨σ0, hσ0⟩ := hFne
  have hne : F.Nonempty := ⟨σ0, hσ0⟩
  refine ⟨fun α hα => ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun ρ hρ => ⟨?_, E.lp_tendsto hρ⟩, ?_, ?_⟩
  · refine Set.eq_empty_of_forall_notMem fun ρ ⟨⟨_, hlt⟩, hρF⟩ => ?_
    exact absurd (le_csSup (E.lp_bdd hF hα) ⟨ρ, hρF, rfl⟩) (not_le.mpr hlt)
  · exact le_trans (E.lp_ge (hF hσ0) α) (le_csSup (E.lp_bdd hF hα) ⟨σ0, hσ0, rfl⟩)
  · apply csSup_le (hne.image _)
    rintro _ ⟨σ, hσ, rfl⟩
    exact (E.lp_le_linf (hF hσ) hα).trans (E.linf_free_le hσ (hF hσ))
  · refine Set.eq_empty_of_forall_notMem fun ρ ⟨⟨_, hlt⟩, hρF⟩ => ?_
    exact absurd (le_csSup (E.linf_bdd hF) ⟨ρ, hρF, rfl⟩) (not_le.mpr hlt)
  · exact le_trans (E.linf_ge (hF hσ0)) (le_csSup (E.linf_bdd hF) ⟨σ0, hσ0, rfl⟩)
  · apply csSup_le (hne.image _)
    rintro _ ⟨σ, hσ, rfl⟩
    exact E.linf_free_le hσ (hF hσ)
  · intro p hp q _ hpq
    exact E.lp_mono hρ hp hpq
  · intro p hp q hq hpq
    apply csSup_le (hne.image _)
    rintro _ ⟨σ, hσ, rfl⟩
    exact (E.lp_mono (hF hσ) hp hpq).trans (le_csSup (E.lp_bdd hF hq) ⟨σ, hσ, rfl⟩)
  · rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨_, ⟨σ, hσ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image _) ha
      filter_upwards [(E.lp_tendsto (hF hσ)).eventually (lt_mem_nhds hlt), eventually_ge_atTop (1:ℝ)]
        with α h1 h2
      exact lt_of_lt_of_le h1 (le_csSup (E.lp_bdd hF h2) ⟨σ, hσ, rfl⟩)
    · intro b hb
      filter_upwards [eventually_ge_atTop (1:ℝ)] with α hα
      exact lt_of_le_of_lt (E.thr_le_linf hF hne hα) hb

end WitnessExpansion

theorem solution {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ WitnessExpansion.States D) (hFne : F.Nonempty) (hFc : Convex ℝ F)
    (E : WitnessExpansion.WitnessEnsemble D F) :
    (∀ α : ℝ, 1 ≤ α → E.detected α ∩ F = ∅ ∧ 0 ≤ E.threshold α ∧ E.threshold α ≤ 1) ∧
    (E.detectedInf ∩ F = ∅ ∧ 0 ≤ E.thresholdInf ∧ E.thresholdInf ≤ 1) ∧
    (∀ ρ : Matrix D D ℂ, WitnessExpansion.IsState ρ →
      MonotoneOn (fun α => E.lpNorm α ρ) (Set.Ici 1) ∧
      Filter.Tendsto (fun α => E.lpNorm α ρ) Filter.atTop (nhds (E.linfNorm ρ))) ∧
    (MonotoneOn E.threshold (Set.Ici 1) ∧
      Filter.Tendsto E.threshold Filter.atTop (nhds E.thresholdInf)) :=
  WitnessExpansion.main F hF hFne hFc E
