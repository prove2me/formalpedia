-- Prove2me | solution 1 for Arxivphysics_0610143.weak_vacuum_flux_balance
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T22:31:19.421072+00:00
-- url     : https://prove2.me/submissions/42abd3f9-7979-4333-8d0d-9ffda77a6067

import Mathlib
import Definitions.hex_fb.hex_e9.Def_Arxivphysics_0610143_Basic

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace WeakVacuumFluxProof

open Arxivphysics_0610143

/-! ### Section 1: Algebraic and regularity properties of `tmCoeff` and `tmPot` -/

lemma rotJ_transpose_mul_rotJ : rotJᵀ * rotJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotJ, Matrix.mul_apply, Fin.sum_univ_two]

lemma xzBlock_one : xzBlock (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xzBlock]

lemma inPlaneCoeff_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    inPlaneCoeff M 0 0 = M⁻¹ 1 1 ∧
    inPlaneCoeff M 0 1 = -M⁻¹ 1 0 ∧
    inPlaneCoeff M 1 0 = -M⁻¹ 0 1 ∧
    inPlaneCoeff M 1 1 = M⁻¹ 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [inPlaneCoeff, rotJ, Matrix.mul_apply, Fin.sum_univ_two]

lemma tmCoeff_symm {d h : ℝ} {ε : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsPeriodicSlabTensor d h ε) (p : ℝ × ℝ) :
    (tmCoeff ε p)ᵀ = tmCoeff ε p := by
  have hxz : (xzBlock (ε p))ᵀ = xzBlock (ε p) := by
    have hsym : ∀ a b : Fin 3, ε p b a = ε p a b := fun a b => by
      have h1 := congr_fun (congr_fun (hε.2.2.2.2.1 p) a) b
      simpa [Matrix.transpose_apply] using h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xzBlock, hsym]
  have hinv : ((xzBlock (ε p))⁻¹)ᵀ = (xzBlock (ε p))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hxz]
  simp only [tmCoeff, inPlaneCoeff, Matrix.transpose_mul, Matrix.transpose_transpose, hinv,
    Matrix.mul_assoc]

lemma tmCoeff_periodic {d h : ℝ} {ε : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsPeriodicSlabTensor d h ε) (x z : ℝ) :
    tmCoeff ε (x + d, z) = tmCoeff ε (x, z) := by
  simp only [tmCoeff, hε.2.2.2.2.2.2.1 x z]

lemma tmCoeff_vacuum {d h : ℝ} {ε : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsPeriodicSlabTensor d h ε) {x z : ℝ} (hz : h < |z|) :
    tmCoeff ε (x, z) = 1 := by
  simp only [tmCoeff, hε.2.2.2.2.2.2.2 x z hz, xzBlock_one, inv_one, inPlaneCoeff,
    Matrix.mul_one, rotJ_transpose_mul_rotJ]

lemma tmCoeff_measurable {d h : ℝ} {ε : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsPeriodicSlabTensor d h ε) (i j : Fin 2) :
    Measurable (fun p => tmCoeff ε p i j) := by
  have hm := hε.2.1
  fin_cases i <;> fin_cases j
  · change Measurable (fun p => tmCoeff ε p 0 0)
    have : (fun p => tmCoeff ε p 0 0) = fun p => (xzBlock (ε p))⁻¹ 1 1 :=
      funext fun p => (inPlaneCoeff_apply _).1
    rw [this]; exact hm 1 1
  · change Measurable (fun p => tmCoeff ε p 0 1)
    have : (fun p => tmCoeff ε p 0 1) = fun p => -((xzBlock (ε p))⁻¹ 1 0) :=
      funext fun p => (inPlaneCoeff_apply _).2.1
    rw [this]; exact (hm 1 0).neg
  · change Measurable (fun p => tmCoeff ε p 1 0)
    have : (fun p => tmCoeff ε p 1 0) = fun p => -((xzBlock (ε p))⁻¹ 0 1) :=
      funext fun p => (inPlaneCoeff_apply _).2.2.1
    rw [this]; exact (hm 0 1).neg
  · change Measurable (fun p => tmCoeff ε p 1 1)
    have : (fun p => tmCoeff ε p 1 1) = fun p => (xzBlock (ε p))⁻¹ 0 0 :=
      funext fun p => (inPlaneCoeff_apply _).2.2.2
    rw [this]; exact hm 0 0

lemma tmCoeff_bounded {d h : ℝ} {ε : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : IsPeriodicSlabTensor d h ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p i j, ‖tmCoeff ε p i j‖ ≤ C := by
  rcases hε.2.2.1 with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun p i j => ?_⟩
  have hle : ∀ a b, ‖(xzBlock (ε p))⁻¹ a b‖ ≤ max C 0 :=
    fun a b => le_trans ((hC p).2 a b) (le_max_left _ _)
  fin_cases i <;> fin_cases j
  · change ‖tmCoeff ε p 0 0‖ ≤ max C 0
    rw [tmCoeff, (inPlaneCoeff_apply _).1]; exact hle 1 1
  · change ‖tmCoeff ε p 0 1‖ ≤ max C 0
    rw [tmCoeff, (inPlaneCoeff_apply _).2.1, norm_neg]; exact hle 1 0
  · change ‖tmCoeff ε p 1 0‖ ≤ max C 0
    rw [tmCoeff, (inPlaneCoeff_apply _).2.2.1, norm_neg]; exact hle 0 1
  · change ‖tmCoeff ε p 1 1‖ ≤ max C 0
    rw [tmCoeff, (inPlaneCoeff_apply _).2.2.2]; exact hle 0 0

lemma tmPot_measurable {d h : ℝ} {μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hμ : IsPeriodicSlabTensor d h μ) : Measurable (tmPot μ) :=
  hμ.1 1 1

lemma tmPot_bounded {d h : ℝ} {μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hμ : IsPeriodicSlabTensor d h μ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖tmPot μ p‖ ≤ C := by
  rcases hμ.2.2.1 with ⟨C, hC⟩
  exact ⟨max C 0, le_max_right _ _, fun p => le_trans ((hC p).1 1 1) (le_max_left _ _)⟩

/-! ### Section 2: Mollification and `L²_loc` approximation -/

noncomputable def bumpSeq (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hn]
    linarith

noncomputable def mollify (n : ℕ) (v : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  convolution ((bumpSeq n).normed volume) v (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma bumpSeq_rOut_le_one (n : ℕ) : (bumpSeq n).rOut ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  rw [div_le_one (by positivity)]
  linarith

lemma bumpSeq_rOut_tendsto : Tendsto (fun n => (bumpSeq n).rOut) atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

lemma bumpSeq_contDiff_normed (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) ((bumpSeq n).normed volume) :=
  (bumpSeq n).contDiff_normed

lemma bumpSeq_continuous_normed (n : ℕ) :
    Continuous ((bumpSeq n).normed volume) :=
  (bumpSeq_contDiff_normed n).continuous

lemma mp_sub_left (p : ℝ × ℝ) :
    MeasurePreserving (fun y : ℝ × ℝ => p - y) volume volume := by
  have h : (fun y : ℝ × ℝ => p - y) = (fun y => p + y) ∘ (fun y => -y) := by
    ext y <;> simp [sub_eq_add_neg]
  rw [h]
  exact (measurePreserving_add_left volume p).comp (Measure.measurePreserving_neg volume)

lemma isFiniteMeasure_restrict_closedBall (R : ℝ) :
    IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (ProperSpace.isCompact_closedBall _ _).measure_lt_top⟩

lemma locallyIntegrable_of_memLp_closedBall {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R))) :
    LocallyIntegrable v volume := by
  intro x
  have := isFiniteMeasure_restrict_closedBall (‖x‖ + 1)
  refine ⟨Metric.closedBall (0 : ℝ × ℝ) (‖x‖ + 1), ?_, ?_⟩
  · exact Metric.closedBall_mem_nhds_of_mem (by simp [Metric.mem_ball, dist_zero_right])
  · have h1 : MemLp v 1 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (‖x‖ + 1))) :=
      (hv (‖x‖ + 1)).mono_exponent (by norm_num)
    exact memLp_one_iff_integrable.mp h1

lemma contDiff_mollify {v : ℝ × ℝ → ℂ} (hv : LocallyIntegrable v volume) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify n v) :=
  HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (bumpSeq n).hasCompactSupport_normed (bumpSeq_contDiff_normed n) hv

lemma mollify_apply (n : ℕ) (v : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    mollify n v p = ∫ t, ((bumpSeq n).normed volume t : ℂ) * v (p - t) := by
  simp only [mollify, convolution, ContinuousLinearMap.lsmul_apply, Complex.real_smul]

lemma mollify_apply_swap (n : ℕ) (v : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    mollify n v p = ∫ y, ((bumpSeq n).normed volume (p - y) : ℂ) * v y := by
  rw [mollify_apply]
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y => ((bumpSeq n).normed volume (p - y) : ℂ) * v y) volume p
  simpa using h

lemma fderiv_mollify_eq_mollify_weakGrad {u : ℝ × ℝ → ℂ} {g : ℝ × ℝ → Fin 2 → ℂ}
    (hu : LocallyIntegrable u volume)
    (hwg : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g p i * ((φ p : ℝ) : ℂ))
    (n : ℕ) (p : ℝ × ℝ) (i : Fin 2) :
    fderiv ℝ (mollify n u) p (coordDir i) = mollify n (fun y => g y i) p := by
  set ρ : ℝ × ℝ → ℝ := (bumpSeq n).normed volume
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := bumpSeq_contDiff_normed n
  have hρ_cs : HasCompactSupport ρ := (bumpSeq n).hasCompactSupport_normed
  have hfd := HasCompactSupport.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hρ_cs (hρ_cd.of_le (by simp)) hu p
  unfold mollify
  rw [hfd.fderiv]
  set L := ContinuousLinearMap.precompL (ℝ × ℝ) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
  have hint : Integrable (fun t : ℝ × ℝ => L (fderiv ℝ ρ t) (u (p - t))) volume :=
    ((hρ_cs.fderiv ℝ).convolutionExists_left L (hρ_cd.continuous_fderiv (by simp)) hu p).integrable
  have happ : (convolution (fderiv ℝ ρ) u L volume p) (coordDir i) =
      ∫ t, ((fderiv ℝ ρ t (coordDir i) : ℝ) : ℂ) * u (p - t) := by
    rw [convolution_def, ContinuousLinearMap.integral_apply hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp [L, ContinuousLinearMap.precompL_apply, Complex.real_smul]
  rw [happ]
  have hswap : ∫ t, ((fderiv ℝ ρ t (coordDir i) : ℝ) : ℂ) * u (p - t) =
      ∫ y, ((fderiv ℝ ρ (p - y) (coordDir i) : ℝ) : ℂ) * u y := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun y => ((fderiv ℝ ρ (p - y) (coordDir i) : ℝ) : ℂ) * u y) volume p
    simpa using h
  rw [hswap]
  let τ : ℝ × ℝ → ℝ := fun y => ρ (p - y)
  have hτ_cd : ContDiff ℝ (⊤ : ℕ∞) τ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hτ_cs : HasCompactSupport τ := hρ_cs.comp_homeomorph (Homeomorph.subLeft p)
  have hτ_fd : ∀ y, fderiv ℝ τ y (coordDir i) = - fderiv ℝ ρ (p - y) (coordDir i) := by
    intro y
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ (p - y)) (p - y) :=
      (hρ_cd.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => p - z) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) y := by
      have hsub : HasFDerivAt (fun z : ℝ × ℝ => p - z) (0 - ContinuousLinearMap.id ℝ (ℝ × ℝ)) y :=
        (hasFDerivAt_const p y).sub (hasFDerivAt_id y)
      rwa [zero_sub] at hsub
    have h3 : HasFDerivAt τ ((fderiv ℝ ρ (p - y)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) y :=
      h1.comp y h2
    rw [h3.fderiv]
    simp
  have hweak := hwg i τ hτ_cd hτ_cs
  have hrew : ∫ y, u y * ((fderiv ℝ τ y (coordDir i) : ℝ) : ℂ) =
      -(∫ y, ((fderiv ℝ ρ (p - y) (coordDir i) : ℝ) : ℂ) * u y) := by
    rw [← integral_neg]
    congr 1; ext y
    rw [hτ_fd y]
    push_cast
    ring
  rw [hrew] at hweak
  have hneg : ∫ y, ((fderiv ℝ ρ (p - y) (coordDir i) : ℝ) : ℂ) * u y =
      ∫ y, g y i * ((τ y : ℝ) : ℂ) := neg_inj.mp hweak
  rw [hneg]
  change ∫ y, g y i * ((τ y : ℝ) : ℂ) = mollify n (fun y => g y i) p
  rw [mollify_apply_swap]
  congr 1; ext y
  simp [τ, ρ, mul_comm]

lemma memLp_sq_norm_of_memLp_two {w : ℝ × ℝ → ℂ} (hw : MemLp w 2 volume) :
    Integrable (fun p => ‖w p‖ ^ 2) volume := by
  simpa [Real.rpow_two] using hw.integrable_norm_rpow (by norm_num) (by norm_num)

lemma integrable_bump_mul_norm_sq (n : ℕ) {w : ℝ × ℝ → ℂ} (hw : MemLp w 2 volume) (p : ℝ × ℝ) :
    Integrable (fun y => (bumpSeq n).normed volume y * ‖w (p - y)‖ ^ 2) volume := by
  have hρ_cont : Continuous ((bumpSeq n).normed volume) := bumpSeq_continuous_normed n
  obtain ⟨M, hM⟩ := hρ_cont.bounded_above_of_compact_support (bumpSeq n).hasCompactSupport_normed
  have hsq : Integrable (fun y => ‖w (p - y)‖ ^ 2) volume :=
    (memLp_sq_norm_of_memLp_two hw).comp_sub_left p
  refine (hsq.const_mul M).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact hρ_cont.aestronglyMeasurable.mul
      (((hw.aestronglyMeasurable.comp_measurePreserving (mp_sub_left p)).norm).pow 2)
  · rw [Real.norm_of_nonneg (mul_nonneg ((bumpSeq n).nonneg_normed y) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_of_nonneg ((bumpSeq n).nonneg_normed y)] using hM y) (sq_nonneg _)

lemma integrable_bump_mul_norm (n : ℕ) {w : ℝ × ℝ → ℂ} (hw : MemLp w 2 volume) (p : ℝ × ℝ) :
    Integrable (fun y => (bumpSeq n).normed volume y * ‖w (p - y)‖) volume := by
  have hρ_int : Integrable ((bumpSeq n).normed volume) volume :=
    (bumpSeq_continuous_normed n).integrable_of_hasCompactSupport
      (bumpSeq n).hasCompactSupport_normed
  have hsq := integrable_bump_mul_norm_sq n hw p
  refine (hρ_int.add hsq).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact (bumpSeq_continuous_normed n).aestronglyMeasurable.mul
      (hw.aestronglyMeasurable.comp_measurePreserving (mp_sub_left p)).norm
  · have hρ0 := (bumpSeq n).nonneg_normed (μ := volume) y
    rw [Real.norm_of_nonneg (mul_nonneg hρ0 (norm_nonneg _))]
    have h1 : ‖w (p - y)‖ ≤ 1 + ‖w (p - y)‖ ^ 2 := by nlinarith [sq_nonneg (‖w (p - y)‖ - 1)]
    calc (bumpSeq n).normed volume y * ‖w (p - y)‖
        ≤ (bumpSeq n).normed volume y * (1 + ‖w (p - y)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hρ0
      _ = (bumpSeq n).normed volume y + (bumpSeq n).normed volume y * ‖w (p - y)‖ ^ 2 := by ring

lemma norm_mollify_sq_le (n : ℕ) {w : ℝ × ℝ → ℂ} (hw : MemLp w 2 volume) (p : ℝ × ℝ) :
    ‖mollify n w p‖ ^ 2 ≤ ∫ y, (bumpSeq n).normed volume y * ‖w (p - y)‖ ^ 2 := by
  set ρ := (bumpSeq n).normed volume
  set c : ℝ := ∫ y, ρ y * ‖w (p - y)‖
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := (bumpSeq n).nonneg_normed
  have hρ_int1 : ∫ y, ρ y = 1 := (bumpSeq n).integral_normed
  have hρ_int : Integrable ρ volume :=
    (bumpSeq_continuous_normed n).integrable_of_hasCompactSupport
      (bumpSeq n).hasCompactSupport_normed
  have h1 : ‖mollify n w p‖ ≤ c := by
    rw [mollify_apply]
    calc ‖∫ y, (ρ y : ℂ) * w (p - y)‖
        ≤ ∫ y, ‖(ρ y : ℂ) * w (p - y)‖ := norm_integral_le_integral_norm _
      _ = ∫ y, ρ y * ‖w (p - y)‖ := by
          congr 1; ext y
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_nonneg y)]
  have hc0 : 0 ≤ c := integral_nonneg fun y => mul_nonneg (hρ_nonneg y) (norm_nonneg _)
  have hsq_nonneg : 0 ≤ ∫ y, ρ y * (‖w (p - y)‖ - c) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hρ_nonneg y) (sq_nonneg _)
  have hexp : (fun y => ρ y * (‖w (p - y)‖ - c) ^ 2) =
      fun y => (ρ y * ‖w (p - y)‖ ^ 2 - (2 * c) * (ρ y * ‖w (p - y)‖)) + c ^ 2 * ρ y := by
    ext y; ring
  rw [hexp] at hsq_nonneg
  have hi_sq : Integrable (fun y => ρ y * ‖w (p - y)‖ ^ 2) volume :=
    integrable_bump_mul_norm_sq n hw p
  have hi_n : Integrable (fun y => ρ y * ‖w (p - y)‖) volume :=
    integrable_bump_mul_norm n hw p
  have hi_sub : Integrable (fun y => ρ y * ‖w (p - y)‖ ^ 2 - 2 * c * (ρ y * ‖w (p - y)‖)) volume :=
    hi_sq.sub (hi_n.const_mul (2 * c))
  rw [integral_add hi_sub (hρ_int.const_mul (c ^ 2)),
      integral_sub hi_sq (hi_n.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, hρ_int1] at hsq_nonneg
  have hcsq : c ^ 2 ≤ ∫ y, ρ y * ‖w (p - y)‖ ^ 2 := by
    change 0 ≤ (∫ y, ρ y * ‖w (p - y)‖ ^ 2) - 2 * c * c + c ^ 2 * 1 at hsq_nonneg
    linarith
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) hcsq

lemma eLpNorm_mollify_le (n : ℕ) {w : ℝ × ℝ → ℂ} (hw : MemLp w 2 volume) :
    eLpNorm (mollify n w) 2 volume ≤ eLpNorm w 2 volume := by
  set ρ := (bumpSeq n).normed volume
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := (bumpSeq n).nonneg_normed
  have hρ_int : Integrable ρ volume :=
    (bumpSeq_continuous_normed n).integrable_of_hasCompactSupport
      (bumpSeq n).hasCompactSupport_normed
  have hρ_meas : Measurable ρ := (bumpSeq_continuous_normed n).measurable
  set w' : ℝ × ℝ → ℂ := hw.aestronglyMeasurable.mk w
  have hw'_meas : Measurable w' := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hww' : w =ᵐ[volume] w' := hw.aestronglyMeasurable.ae_eq_mk
  have hw' : MemLp w' 2 volume := hw.ae_eq hww'
  have hm_eq : mollify n w = mollify n w' := by
    ext p
    simp only [mollify_apply]
    refine integral_congr_ae ?_
    have hshift : (fun t => w (p - t)) =ᵐ[volume] (fun t => w' (p - t)) :=
      (mp_sub_left p).quasiMeasurePreserving.ae_eq_comp hww'
    filter_upwards [hshift] with t ht
    rw [ht]
  rw [hm_eq, eLpNorm_congr_ae hww']
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hconv : ∀ f : ℝ × ℝ → ℂ, ∀ p, ‖f p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f p‖ ^ 2) := by
    intro f p
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  simp_rw [hconv]
  calc ∫⁻ p, ENNReal.ofReal (‖mollify n w' p‖ ^ 2)
      ≤ ∫⁻ p, ENNReal.ofReal (∫ y, ρ y * ‖w' (p - y)‖ ^ 2) :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal (norm_mollify_sq_le n hw' p)
    _ = ∫⁻ p, ∫⁻ y, ENNReal.ofReal (ρ y * ‖w' (p - y)‖ ^ 2) := by
        congr 1; ext p
        exact ofReal_integral_eq_lintegral_ofReal (integrable_bump_mul_norm_sq n hw' p)
          (ae_of_all _ fun y => mul_nonneg (hρ_nonneg y) (sq_nonneg _))
    _ = ∫⁻ y, ∫⁻ p, ENNReal.ofReal (ρ y * ‖w' (p - y)‖ ^ 2) := by
        refine lintegral_lintegral_swap ?_
        have h1 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ρ q.2) :=
          hρ_meas.comp measurable_snd
        have h2 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ‖w' (q.1 - q.2)‖ ^ 2) :=
          ((hw'_meas.comp (measurable_fst.sub measurable_snd)).norm).pow_const 2
        exact ((h1.mul h2).ennreal_ofReal).aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (ρ y) * ∫⁻ p, ENNReal.ofReal (‖w' (p - y)‖ ^ 2) := by
        congr 1; ext y
        simp_rw [ENNReal.ofReal_mul (hρ_nonneg y)]
        exact lintegral_const_mul' _ _ (by simp)
    _ = ∫⁻ y, ENNReal.ofReal (ρ y) * ∫⁻ p, ENNReal.ofReal (‖w' p‖ ^ 2) := by
        congr 1; ext y
        congr 1
        exact lintegral_sub_right_eq_self (fun p => ENNReal.ofReal (‖w' p‖ ^ 2)) y
    _ = (∫⁻ y, ENNReal.ofReal (ρ y)) * ∫⁻ p, ENNReal.ofReal (‖w' p‖ ^ 2) := by
        exact lintegral_mul_const' _ _ (by
          rw [← ofReal_integral_eq_lintegral_ofReal (memLp_sq_norm_of_memLp_two hw')
            (ae_of_all _ fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_ne_top)
    _ = ∫⁻ p, ENNReal.ofReal (‖w' p‖ ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nonneg),
          (bumpSeq n).integral_normed, ENNReal.ofReal_one, one_mul]

lemma memLp_mollify (n : ℕ) {w : ℝ × ℝ → ℂ} (hw : MemLp w 2 volume) :
    MemLp (mollify n w) 2 volume := by
  refine ⟨(contDiff_mollify (hw.locallyIntegrable (by norm_num)) n).continuous.aestronglyMeasurable, ?_⟩
  exact lt_of_le_of_lt (eLpNorm_mollify_le n hw) hw.eLpNorm_lt_top

lemma mollify_sub (n : ℕ) {u v : ℝ × ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (p : ℝ × ℝ) : mollify n (u - v) p = mollify n u p - mollify n v p := by
  simp only [mollify_apply, Pi.sub_apply, mul_sub]
  have hint : ∀ f : ℝ × ℝ → ℂ, MemLp f 2 volume →
      Integrable (fun t => ((bumpSeq n).normed volume t : ℂ) * f (p - t)) volume := by
    intro f hf
    refine (integrable_bump_mul_norm n hf p).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (Complex.continuous_ofReal.comp (bumpSeq_continuous_normed n)).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_measurePreserving (mp_sub_left p))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((bumpSeq n).nonneg_normed t)]
  exact integral_sub (hint u hu) (hint v hv)

lemma tendsto_eLpNorm_mollify_sub {w : ℝ × ℝ → ℂ} (hw : MemLp w 2 volume) :
    Tendsto (fun n => eLpNorm (fun p => mollify n w p - w p) 2 volume) atTop (nhds 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (3 * δ) ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, by norm_num, by simp [htop]⟩
    · refine ⟨ε.toReal / 3, by
        have : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
        linarith, ?_⟩
      rw [show 3 * (ε.toReal / 3) = ε.toReal by ring, ENNReal.ofReal_toReal htop]
  have hδ_ne : ENNReal.ofReal δ ≠ 0 := by positivity
  obtain ⟨c, hc_cs, hc_le, hc_cont, hc_mem⟩ :=
    hw.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ_ne
  obtain ⟨R, hR⟩ := hc_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set R₁ : ℝ := max R 0 + 1
  have hB_fin : volume (Metric.closedBall (0 : ℝ × ℝ) R₁) < ⊤ :=
    (ProperSpace.isCompact_closedBall _ _).measure_lt_top
  set V : ℝ := (volume (Metric.closedBall (0 : ℝ × ℝ) R₁)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  set η : ℝ := δ / (Real.sqrt V + 1)
  have hη_pos : 0 < η := by positivity
  have huc : UniformContinuous c := hc_cs.uniformContinuous_of_continuous hc_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨r, hr_pos, hr⟩ := huc η hη_pos
  have hev : ∀ᶠ n in atTop, (bumpSeq n).rOut < r :=
    bumpSeq_rOut_tendsto.eventually (gt_mem_nhds hr_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have hmc_le : eLpNorm (fun p => mollify n c p - c p) 2 volume ≤ ENNReal.ofReal δ := by
    have hpt : ∀ p, ‖mollify n c p - c p‖ ≤
        (Metric.closedBall (0 : ℝ × ℝ) R₁).indicator (fun _ => η) p := by
      intro p
      by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R₁
      · rw [Set.indicator_of_mem hp]
        have hdist := ContDiffBump.dist_normed_convolution_le (φ := bumpSeq n) (μ := volume)
          (g := c) (x₀ := p) (ε := η) hc_cont.aestronglyMeasurable (fun x hx => ?_)
        · simpa [mollify, dist_eq_norm] using hdist
        · exact (hr (lt_trans (by simpa [dist_comm] using hx) (hN n hn))).le
      · rw [Set.indicator_of_notMem hp]
        have hcp : c p = 0 := by
          by_contra hne
          have hmem : p ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR (subset_tsupport c hne)
          exact hp (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0]) hmem)
        have hm0 : mollify n c p = 0 := by
          rw [mollify_apply]
          refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
          by_cases ht : t ∈ Metric.ball (0 : ℝ × ℝ) (bumpSeq n).rOut
          · have hpt_out : p - t ∉ Metric.closedBall (0 : ℝ × ℝ) R := by
              intro hmem
              have h1 : ‖p - t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
              have h2 : ‖t‖ < 1 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht)
                (bumpSeq_rOut_le_one n)
              have h3 : ‖p‖ ≤ ‖p - t‖ + ‖t‖ := by simpa using norm_add_le (p - t) t
              have h4 : ‖p‖ ≤ R₁ := by linarith [le_max_left R 0]
              exact hp (by simpa [Metric.mem_closedBall, dist_zero_right] using h4)
            have hc0 : c (p - t) = 0 := by
              by_contra hne
              exact hpt_out (hR (subset_tsupport c hne))
            simp [hc0]
          · have hρ0 : (bumpSeq n).normed volume t = 0 := by
              by_contra hne
              exact ht ((bumpSeq n).support_normed_eq (μ := volume) ▸ hne)
            simp [hρ0]
        simp [hcp, hm0]
    have hle1 : eLpNorm (fun p => mollify n c p - c p) 2 volume ≤
        eLpNorm ((Metric.closedBall (0 : ℝ × ℝ) R₁).indicator (fun _ => η)) 2 volume :=
      eLpNorm_mono fun p => by
        simpa [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hη_pos.le) p)] using hpt p
    refine le_trans hle1 ?_
    rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div, Real.enorm_eq_ofReal hη_pos.le]
    rw [← ENNReal.ofReal_toReal hB_fin.ne]
    change ENNReal.ofReal η * ENNReal.ofReal V ^ (2 : ℝ)⁻¹ ≤ ENNReal.ofReal δ
    rw [ENNReal.ofReal_rpow_of_nonneg hV_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
      ← ENNReal.ofReal_mul hη_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← one_div, ← Real.sqrt_eq_rpow]
    change (δ / (Real.sqrt V + 1)) * Real.sqrt V ≤ δ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg V]
  have hsplit : (fun p => mollify n w p - w p) =
      (fun p => mollify n (w - c) p + ((mollify n c p - c p) + (c p - w p))) := by
    ext p
    rw [mollify_sub n hw hc_mem p]
    ring
  rw [hsplit]
  have h1 : eLpNorm (mollify n (w - c)) 2 volume ≤ ENNReal.ofReal δ :=
    le_trans (eLpNorm_mollify_le n (hw.sub hc_mem)) hc_le
  have h2 : eLpNorm (fun p => c p - w p) 2 volume ≤ ENNReal.ofReal δ := by
    have : (fun p => c p - w p) = -(w - c) := by ext p; simp
    rw [this, eLpNorm_neg]
    exact hc_le
  have htri1 := eLpNorm_add_le
    (memLp_mollify n (hw.sub hc_mem)).aestronglyMeasurable
    (((memLp_mollify n hc_mem).sub hc_mem).add (hc_mem.sub hw)).aestronglyMeasurable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have htri2 := eLpNorm_add_le
    ((memLp_mollify n hc_mem).sub hc_mem).aestronglyMeasurable
    (hc_mem.sub hw).aestronglyMeasurable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc eLpNorm (fun p => mollify n (w - c) p + ((mollify n c p - c p) + (c p - w p))) 2 volume
      ≤ eLpNorm (mollify n (w - c)) 2 volume +
          eLpNorm (fun p => (mollify n c p - c p) + (c p - w p)) 2 volume := htri1
    _ ≤ eLpNorm (mollify n (w - c)) 2 volume +
          (eLpNorm (fun p => mollify n c p - c p) 2 volume +
            eLpNorm (fun p => c p - w p) 2 volume) := add_le_add_right htri2 _
    _ ≤ ENNReal.ofReal δ + (ENNReal.ofReal δ + ENNReal.ofReal δ) :=
        add_le_add h1 (add_le_add hmc_le h2)
    _ = ENNReal.ofReal (3 * δ) := by
        rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le, ← ENNReal.ofReal_add hδ_pos.le (by positivity)]
        congr 1; ring
    _ ≤ ε := hδ_le

lemma mollify_eq_mollify_indicator {v : ℝ × ℝ → ℂ} {R : ℝ} (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R) :
    mollify n v p = mollify n ((Metric.closedBall (0 : ℝ × ℝ) (R + 1)).indicator v) p := by
  simp only [mollify_apply]
  congr 1; ext t
  by_cases ht : t ∈ Metric.ball (0 : ℝ × ℝ) (bumpSeq n).rOut
  · have hmem : p - t ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 1) := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hp ⊢
      have ht0 : ‖t‖ < (bumpSeq n).rOut := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have ht1 : ‖t‖ ≤ 1 := le_trans ht0.le (bumpSeq_rOut_le_one n)
      calc ‖p - t‖ ≤ ‖p‖ + ‖t‖ := norm_sub_le p t
        _ ≤ R + 1 := add_le_add hp ht1
    rw [Set.indicator_of_mem hmem]
  · have hρ0 : (bumpSeq n).normed volume t = 0 := by
      by_contra hne
      exact ht ((bumpSeq n).support_normed_eq (μ := volume) ▸ hne)
    simp [hρ0]

lemma memLp_indicator_closedBall {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R))) (R : ℝ) :
    MemLp ((Metric.closedBall (0 : ℝ × ℝ) R).indicator v) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_closedBall).mpr (hv R)

lemma eLpNorm_two_toReal_eq {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal = (∫ p, ‖f p‖ ^ 2) ^ (2 : ℝ)⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hconv : ∀ p, ‖f p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f p‖ ^ 2) := fun p => by
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  simp_rw [hconv]
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_sq_norm_of_memLp_two hf)
    (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]

lemma tendsto_integral_mul_mollify {f v : ℝ × ℝ → ℂ} {R : ℝ}
    (hf_supp : ∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) R → f p = 0)
    (hf_mem : MemLp f 2 volume)
    (hv : ∀ R' : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R'))) :
    Tendsto (fun n => ∫ p, f p * mollify n v p) atTop (nhds (∫ p, f p * v p)) := by
  set w : ℝ × ℝ → ℂ := (Metric.closedBall (0 : ℝ × ℝ) (R + 1)).indicator v
  have hw : MemLp w 2 volume := memLp_indicator_closedBall hv (R + 1)
  have heq : ∀ n, ∫ p, f p * mollify n v p = ∫ p, f p * mollify n w p := by
    intro n; congr 1; ext p
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · rw [mollify_eq_mollify_indicator n hp]
    · simp [hf_supp p hp]
  have heq0 : ∫ p, f p * v p = ∫ p, f p * w p := by
    congr 1; ext p
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · have hp1 : p ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 1) :=
        Metric.closedBall_subset_closedBall (by linarith) hp
      simp [w, Set.indicator_of_mem hp1]
    · simp [hf_supp p hp]
  simp_rw [heq, heq0]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcs : ∀ n, dist (∫ p, f p * mollify n w p) (∫ p, f p * w p) ≤
      (eLpNorm f 2 volume).toReal * (eLpNorm (fun p => mollify n w p - w p) 2 volume).toReal := by
    intro n
    have hmw := memLp_mollify n hw
    have hi1 : Integrable (fun p => f p * mollify n w p) volume :=
      hf_mem.integrable_mul hmw
    have hi2 : Integrable (fun p => f p * w p) volume :=
      hf_mem.integrable_mul hw
    rw [dist_eq_norm, ← integral_sub hi1 hi2]
    have hsub : (fun p => f p * mollify n w p - f p * w p) =
        fun p => f p * (mollify n w p - w p) := by ext p; ring
    rw [hsub]
    calc ‖∫ p, f p * (mollify n w p - w p)‖
        ≤ ∫ p, ‖f p * (mollify n w p - w p)‖ := norm_integral_le_integral_norm _
      _ = ∫ p, ‖f p‖ * ‖mollify n w p - w p‖ := by simp_rw [norm_mul]
      _ ≤ (eLpNorm f 2 volume).toReal *
            (eLpNorm (fun p => mollify n w p - w p) 2 volume).toReal := by
          have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
          have hf' : MemLp f (ENNReal.ofReal 2) volume := h2.symm ▸ hf_mem
          have hdiff_m : MemLp (fun p => mollify n w p - w p) 2 volume := hmw.sub hw
          have hdiff' : MemLp (fun p => mollify n w p - w p) (ENNReal.ofReal 2) volume :=
            h2.symm ▸ hdiff_m
          have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
            Real.HolderConjugate.two_two hf' hdiff'
          rw [eLpNorm_two_toReal_eq hf_mem, eLpNorm_two_toReal_eq hdiff_m]
          simpa [one_div] using h
  have htend : Tendsto (fun n => (eLpNorm f 2 volume).toReal *
      (eLpNorm (fun p => mollify n w p - w p) 2 volume).toReal) atTop (nhds 0) := by
    have h0 : Tendsto (fun n => (eLpNorm (fun p => mollify n w p - w p) 2 volume).toReal)
        atTop (nhds 0) := by
      have h1 := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp
        (tendsto_eLpNorm_mollify_sub hw)
      simpa [Function.comp_def] using h1
    simpa using h0.const_mul (eLpNorm f 2 volume).toReal
  have hev := htend.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, fun n hn => lt_of_le_of_lt (hcs n) (hN n hn)⟩

lemma ae_eq_zero_on_compact_of_integral_mul_test_eq_zero {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    {U K : Set (ℝ × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hzero : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ p, v p * (φ p : ℂ) = 0) :
    ∀ᵐ p ∂(volume.restrict K), v p = 0 := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set w : ℝ × ℝ → ℂ := (Metric.closedBall (0 : ℝ × ℝ) (R + 1)).indicator v
  have hw : MemLp w 2 volume := memLp_indicator_closedBall hv (R + 1)
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ p ∈ K, Metric.closedBall p δ ⊆ U := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_cthickening_subset_open hU hKU
    exact ⟨δ, hδ_pos, fun p hp q hq =>
      hδ_sub (Metric.mem_cthickening_of_dist_le q p δ K hp (by simpa [Metric.mem_closedBall] using hq))⟩
  have hm0 : ∀ᶠ n in atTop, ∀ p ∈ K, mollify n w p = 0 := by
    filter_upwards [bumpSeq_rOut_tendsto.eventually (gt_mem_nhds hδ_pos)] with n hn p hp
    rw [← mollify_eq_mollify_indicator n (hKR hp), mollify_apply_swap]
    let τ : ℝ × ℝ → ℝ := fun y => (bumpSeq n).normed volume (p - y)
    have hτ_cd : ContDiff ℝ (⊤ : ℕ∞) τ :=
      (bumpSeq_contDiff_normed n).comp (contDiff_const.sub contDiff_id)
    have hτ_cs : HasCompactSupport τ :=
      (bumpSeq n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft p)
    have hτ_sub : tsupport τ ⊆ U := by
      refine Set.Subset.trans ?_ (hδ p hp)
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      have hmem : p - y ∈ Metric.ball (0 : ℝ × ℝ) (bumpSeq n).rOut :=
        (bumpSeq n).support_normed_eq (μ := volume) ▸ hy
      simp only [Metric.mem_ball, dist_zero_right] at hmem
      simp only [Metric.mem_closedBall, dist_eq_norm_sub']
      exact (lt_trans hmem hn).le
    simpa [τ, mul_comm] using hzero τ hτ_cd hτ_cs hτ_sub
  have hle : ∀ᶠ n in atTop, eLpNorm (K.indicator w) 2 volume ≤
      eLpNorm (fun p => mollify n w p - w p) 2 volume := by
    filter_upwards [hm0] with n hn
    refine eLpNorm_mono fun p => ?_
    by_cases hp : p ∈ K
    · rw [Set.indicator_of_mem hp, hn p hp]
      simp
    · rw [Set.indicator_of_notMem hp]
      simp
  have h0 : eLpNorm (K.indicator w) 2 volume = 0 :=
    le_antisymm (ge_of_tendsto (tendsto_eLpNorm_mollify_sub hw) hle) bot_le
  have hae : K.indicator w =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (hw.aestronglyMeasurable.indicator hK.measurableSet) (by norm_num)).mp h0
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [hae] with p hp hmem
  have hp1 : p ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) (hKR hmem)
  simpa [w, Set.indicator_of_mem hmem, Set.indicator_of_mem hp1] using hp

/-! ### Section 3: Weak bilinear identity, quasi-periodicity of weak gradient, and cutoff reduction -/

lemma memLp_mul_bounded_compact {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    {b : ℝ × ℝ → ℂ} {R : ℝ} (hb_meas : AEStronglyMeasurable b volume)
    (hb_bd : ∃ C : ℝ, ∀ p, ‖b p‖ ≤ C)
    (hb_supp : ∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) R → b p = 0) :
    MemLp (fun p => b p * v p) 2 volume := by
  rcases hb_bd with ⟨C, hC⟩
  have h1 : (fun p => b p * v p) =
      fun p => b p * (Metric.closedBall (0 : ℝ × ℝ) R).indicator v p := by
    ext p
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · rw [Set.indicator_of_mem hp]
    · simp [hb_supp p hp]
  rw [h1]
  have hw := memLp_indicator_closedBall hv R
  refine (hw.norm.const_mul (max C 0)).mono'
    (hb_meas.mul hw.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (hC p) (le_max_left _ _)) (norm_nonneg _)

lemma integrable_mul_bounded_compact {v : ℝ × ℝ → ℂ}
    (hv : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    {b : ℝ × ℝ → ℂ} {R : ℝ} (hb_meas : AEStronglyMeasurable b volume)
    (hb_bd : ∃ C : ℝ, ∀ p, ‖b p‖ ≤ C)
    (hb_supp : ∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) R → b p = 0) :
    Integrable (fun p => b p * v p) volume := by
  have := isFiniteMeasure_restrict_closedBall R
  have hm := memLp_mul_bounded_compact hv hb_meas hb_bd hb_supp
  have h1 : (fun p => b p * v p) =
      (Metric.closedBall (0 : ℝ × ℝ) R).indicator (fun p => b p * v p) := by
    ext p
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · rw [Set.indicator_of_mem hp]
    · simp [Set.indicator_of_notMem hp, hb_supp p hp]
  rw [h1]
  have hon : IntegrableOn (fun p => b p * v p) (Metric.closedBall (0 : ℝ × ℝ) R) volume :=
    memLp_one_iff_integrable.mp ((hm.restrict (Metric.closedBall (0 : ℝ × ℝ) R)).mono_exponent (by norm_num))
  exact hon.integrable_indicator measurableSet_closedBall

lemma weak_pde_complex {A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ × ℝ → ℂ} {k : ℝ}
    {u : ℝ × ℝ → ℂ} {g : ℝ × ℝ → Fin 2 → ℂ}
    (hA_m : ∀ i j, Measurable (fun p => A p i j))
    (hA_b : ∃ C : ℝ, 0 ≤ C ∧ ∀ p i j, ‖A p i j‖ ≤ C)
    (hs_m : Measurable s) (hs_b : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖s p‖ ≤ C)
    (hu : ∀ R : ℝ, MemLp u 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg : ∀ i R, MemLp (fun p => g p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hpde : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          A p i j * g p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * s p * u p * ((φ p : ℝ) : ℂ)) = 0)
    (ψ : ℝ × ℝ → ℂ) (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∫ p, A p i j * g p j * fderiv ℝ ψ p (coordDir i)) -
      ∫ p, (k : ℂ) ^ 2 * s p * u p * ψ p = 0 := by
  rcases hA_b with ⟨CA, _, hCA⟩
  rcases hs_b with ⟨Cs, _, hCs⟩
  obtain ⟨R, hR⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hint_real : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Integrable (fun p => (∑ i : Fin 2, ∑ j : Fin 2,
          A p i j * g p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * s p * u p * ((φ p : ℝ) : ℂ)) volume := by
    intro φ hφ_cd hφ_cs
    obtain ⟨Rφ, hRφ⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    obtain ⟨Mφ, hMφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
    obtain ⟨Mdφ, hMdφ⟩ := (hφ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hφ_cs.fderiv ℝ)
    refine Integrable.sub ?_ ?_
    · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      have heq : (fun p => A p i j * g p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) =
          fun p => (A p i j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * g p j := by ext p; ring
      rw [heq]
      refine integrable_mul_bounded_compact (hg j) (R := Rφ) ?_ ⟨CA * (Mdφ * ‖coordDir i‖), fun p => ?_⟩ ?_
      · exact (hA_m i j).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real]
        have h1 : ‖fderiv ℝ φ p (coordDir i)‖ ≤ Mdφ * ‖coordDir i‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hMdφ p) (norm_nonneg _))
        exact mul_le_mul (hCA p i j) h1 (norm_nonneg _) (by positivity)
      · intro p hp
        have h0 : fderiv ℝ φ p = 0 := by
          by_contra hne
          exact hp (hRφ (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
        simp [h0]
    · have heq : (fun p => (k : ℂ) ^ 2 * s p * u p * ((φ p : ℝ) : ℂ)) =
          fun p => ((k : ℂ) ^ 2 * s p * ((φ p : ℝ) : ℂ)) * u p := by ext p; ring
      rw [heq]
      refine integrable_mul_bounded_compact hu (R := Rφ) ?_ ⟨‖(k : ℂ) ^ 2‖ * Cs * Mφ, fun p => ?_⟩ ?_
      · exact ((aestronglyMeasurable_const.mul hs_m.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp hφ_cd.continuous).aestronglyMeasurable)
      · rw [norm_mul, norm_mul, Complex.norm_real]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCs p) (norm_nonneg _)) (hMφ p)
          (norm_nonneg _) (by positivity)
      · intro p hp
        have h0 : φ p = 0 := by
          by_contra hne
          exact hp (hRφ (subset_tsupport φ hne))
        simp [h0]
  let ψR : ℝ × ℝ → ℝ := fun p => (ψ p).re
  let ψI : ℝ × ℝ → ℝ := fun p => (ψ p).im
  have hψR_cd : ContDiff ℝ (⊤ : ℕ∞) ψR := Complex.reCLM.contDiff.comp hψ_cd
  have hψI_cd : ContDiff ℝ (⊤ : ℕ∞) ψI := Complex.imCLM.contDiff.comp hψ_cd
  have hψR_cs : HasCompactSupport ψR := hψ_cs.comp_left Complex.zero_re
  have hψI_cs : HasCompactSupport ψI := hψ_cs.comp_left Complex.zero_im
  have hcomb : ∀ p, (ψ p : ℂ) = (ψR p : ℂ) + Complex.I * (ψI p : ℂ) := by
    intro p; simpa [ψR, ψI, mul_comm] using (Complex.re_add_im (ψ p)).symm
  have hfd_comb : ∀ p v, fderiv ℝ ψ p v =
      ((fderiv ℝ ψR p v : ℝ) : ℂ) + Complex.I * ((fderiv ℝ ψI p v : ℝ) : ℂ) := by
    intro p v
    have hdiff := hψ_cd.differentiable (by simp) p
    have hRfd : fderiv ℝ ψR p v = (fderiv ℝ ψ p v).re := by
      have h1 : HasFDerivAt ψR (Complex.reCLM.comp (fderiv ℝ ψ p)) p :=
        Complex.reCLM.hasFDerivAt.comp p hdiff.hasFDerivAt
      rw [h1.fderiv]; rfl
    have hIfd : fderiv ℝ ψI p v = (fderiv ℝ ψ p v).im := by
      have h1 : HasFDerivAt ψI (Complex.imCLM.comp (fderiv ℝ ψ p)) p :=
        Complex.imCLM.hasFDerivAt.comp p hdiff.hasFDerivAt
      rw [h1.fderiv]; rfl
    rw [hRfd, hIfd]
    simpa [mul_comm] using (Complex.re_add_im (fderiv ℝ ψ p v)).symm
  have hsum_zero : ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
        A p i j * g p j * fderiv ℝ ψ p (coordDir i)) -
      (k : ℂ) ^ 2 * s p * u p * ψ p) = 0 := by
    have hlin : (fun p => (∑ i : Fin 2, ∑ j : Fin 2,
          A p i j * g p j * fderiv ℝ ψ p (coordDir i)) -
        (k : ℂ) ^ 2 * s p * u p * ψ p) =
      fun p => ((∑ i : Fin 2, ∑ j : Fin 2,
          A p i j * g p j * ((fderiv ℝ ψR p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * s p * u p * ((ψR p : ℝ) : ℂ)) +
      Complex.I * ((∑ i : Fin 2, ∑ j : Fin 2,
          A p i j * g p j * ((fderiv ℝ ψI p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * s p * u p * ((ψI p : ℝ) : ℂ)) := by
      ext p
      simp only [hfd_comb, hcomb, Fin.sum_univ_two]
      ring
    rw [hlin, integral_add (hint_real ψR hψR_cd hψR_cs)
        ((hint_real ψI hψI_cd hψI_cs).const_mul Complex.I),
      integral_const_mul, hpde ψR hψR_cd hψR_cs, hpde ψI hψI_cd hψI_cs]
    simp
  obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
  obtain ⟨Mdψ, hMdψ⟩ := (hψ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψ_cs.fderiv ℝ)
  have hint_ij : ∀ i j, Integrable (fun p => A p i j * g p j * fderiv ℝ ψ p (coordDir i)) volume := by
    intro i j
    have heq : (fun p => A p i j * g p j * fderiv ℝ ψ p (coordDir i)) =
        fun p => (A p i j * fderiv ℝ ψ p (coordDir i)) * g p j := by ext p; ring
    rw [heq]
    refine integrable_mul_bounded_compact (hg j) (R := R) ?_ ⟨CA * (Mdψ * ‖coordDir i‖), fun p => ?_⟩ ?_
    · exact (hA_m i j).aestronglyMeasurable.mul
        ((hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    · rw [norm_mul]
      have h1 : ‖fderiv ℝ ψ p (coordDir i)‖ ≤ Mdψ * ‖coordDir i‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hMdψ p) (norm_nonneg _))
      exact mul_le_mul (hCA p i j) h1 (norm_nonneg _) (by positivity)
    · intro p hp
      have h0 : fderiv ℝ ψ p = 0 := by
        by_contra hne
        exact hp (hR (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
      simp [h0]
  have hint_u : Integrable (fun p => (k : ℂ) ^ 2 * s p * u p * ψ p) volume := by
    have heq : (fun p => (k : ℂ) ^ 2 * s p * u p * ψ p) =
        fun p => ((k : ℂ) ^ 2 * s p * ψ p) * u p := by ext p; ring
    rw [heq]
    refine integrable_mul_bounded_compact hu (R := R) ?_ ⟨‖(k : ℂ) ^ 2‖ * Cs * Mψ, fun p => ?_⟩ ?_
    · exact (aestronglyMeasurable_const.mul hs_m.aestronglyMeasurable).mul
        hψ_cd.continuous.aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCs p) (norm_nonneg _)) (hMψ p)
        (norm_nonneg _) (by positivity)
    · intro p hp
      have h0 : ψ p = 0 := by
        by_contra hne
        exact hp (hR (subset_tsupport ψ hne))
      simp [h0]
  rw [integral_sub (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j)
      hint_u,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j] at hsum_zero
  simp_rw [integral_finsetSum _ fun j _ => hint_ij _ j] at hsum_zero
  exact hsum_zero

lemma weak_bilinear_one {A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ × ℝ → ℂ} {k : ℝ}
    {u₁ u₂ : ℝ × ℝ → ℂ} {g₁ g₂ : ℝ × ℝ → Fin 2 → ℂ}
    (hA_m : ∀ i j, Measurable (fun p => A p i j))
    (hA_b : ∃ C : ℝ, 0 ≤ C ∧ ∀ p i j, ‖A p i j‖ ≤ C)
    (hs_m : Measurable s) (hs_b : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖s p‖ ≤ C)
    (hu₁ : ∀ R : ℝ, MemLp u₁ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₁ : ∀ i R, MemLp (fun p => g₁ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hpde₁ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ)) = 0)
    (hu₂ : ∀ R : ℝ, MemLp u₂ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₂ : ∀ i R, MemLp (fun p => g₂ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₂ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₂ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₂ p i * ((φ p : ℝ) : ℂ))
    (φ : ℝ × ℝ → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) :
    (∑ i : Fin 2, ∑ j : Fin 2,
        ∫ p, A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * u₂ p) +
    (∑ i : Fin 2, ∑ j : Fin 2,
        ∫ p, A p i j * g₁ p j * ((φ p : ℝ) : ℂ) * g₂ p i) -
    ∫ p, (k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ) * u₂ p = 0 := by
  rcases hA_b with ⟨CA, _, hCA⟩
  rcases hs_b with ⟨Cs, _, hCs⟩
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨Mφ, hMφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
  obtain ⟨Mdφ, hMdφ⟩ := (hφ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφ_cs.fderiv ℝ)
  have hu₂_loc : LocallyIntegrable u₂ volume := locallyIntegrable_of_memLp_closedBall hu₂
  have ht1 : ∀ i j : Fin 2, Tendsto
      (fun n => ∫ p, (A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * mollify n u₂ p)
      atTop (nhds (∫ p, A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * u₂ p)) := by
    intro i j
    refine tendsto_integral_mul_mollify (R := R) ?_ ?_ hu₂
    · intro p hp
      have h0 : fderiv ℝ φ p = 0 := by
        by_contra hne
        exact hp (hR (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
      simp [h0]
    · have heq : (fun p => A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) =
          fun p => (A p i j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * g₁ p j := by ext p; ring
      rw [heq]
      refine memLp_mul_bounded_compact (hg₁ j) (R := R) ?_ ⟨CA * (Mdφ * ‖coordDir i‖), fun p => ?_⟩ ?_
      · exact (hA_m i j).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real]
        have h1 : ‖fderiv ℝ φ p (coordDir i)‖ ≤ Mdφ * ‖coordDir i‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hMdφ p) (norm_nonneg _))
        exact mul_le_mul (hCA p i j) h1 (norm_nonneg _) (by positivity)
      · intro p hp
        have h0 : fderiv ℝ φ p = 0 := by
          by_contra hne
          exact hp (hR (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
        simp [h0]
  have ht2 : ∀ i j : Fin 2, Tendsto
      (fun n => ∫ p, (A p i j * g₁ p j * ((φ p : ℝ) : ℂ)) * mollify n (fun y => g₂ y i) p)
      atTop (nhds (∫ p, A p i j * g₁ p j * ((φ p : ℝ) : ℂ) * g₂ p i)) := by
    intro i j
    refine tendsto_integral_mul_mollify (R := R) ?_ ?_ (hg₂ i)
    · intro p hp
      have h0 : φ p = 0 := by
        by_contra hne
        exact hp (hR (subset_tsupport φ hne))
      simp [h0]
    · have heq : (fun p => A p i j * g₁ p j * ((φ p : ℝ) : ℂ)) =
          fun p => (A p i j * ((φ p : ℝ) : ℂ)) * g₁ p j := by ext p; ring
      rw [heq]
      refine memLp_mul_bounded_compact (hg₁ j) (R := R) ?_ ⟨CA * Mφ, fun p => ?_⟩ ?_
      · exact (hA_m i j).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp hφ_cd.continuous).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hCA p i j) (hMφ p) (norm_nonneg _) (by positivity)
      · intro p hp
        have h0 : φ p = 0 := by
          by_contra hne
          exact hp (hR (subset_tsupport φ hne))
        simp [h0]
  have ht3 : Tendsto
      (fun n => ∫ p, ((k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ)) * mollify n u₂ p)
      atTop (nhds (∫ p, (k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ) * u₂ p)) := by
    refine tendsto_integral_mul_mollify (R := R) ?_ ?_ hu₂
    · intro p hp
      have h0 : φ p = 0 := by
        by_contra hne
        exact hp (hR (subset_tsupport φ hne))
      simp [h0]
    · have heq : (fun p => (k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ)) =
          fun p => ((k : ℂ) ^ 2 * s p * ((φ p : ℝ) : ℂ)) * u₁ p := by ext p; ring
      rw [heq]
      refine memLp_mul_bounded_compact hu₁ (R := R) ?_ ⟨‖(k : ℂ) ^ 2‖ * Cs * Mφ, fun p => ?_⟩ ?_
      · exact (aestronglyMeasurable_const.mul hs_m.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp hφ_cd.continuous).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCs p) (norm_nonneg _)) (hMφ p)
          (norm_nonneg _) (by positivity)
      · intro p hp
        have h0 : φ p = 0 := by
          by_contra hne
          exact hp (hR (subset_tsupport φ hne))
        simp [h0]
  have hseq_zero : ∀ n : ℕ,
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, (A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * mollify n u₂ p) +
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, (A p i j * g₁ p j * ((φ p : ℝ) : ℂ)) * mollify n (fun y => g₂ y i) p) -
      ∫ p, ((k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ)) * mollify n u₂ p = 0 := by
    intro n
    let ψ : ℝ × ℝ → ℂ := fun p => ((φ p : ℝ) : ℂ) * mollify n u₂ p
    have hφc_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p => ((φ p : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hφ_cd
    have hm_cd : ContDiff ℝ (⊤ : ℕ∞) (mollify n u₂) := contDiff_mollify hu₂_loc n
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφc_cd.mul hm_cd
    have hψ_cs : HasCompactSupport ψ :=
      (hφ_cs.comp_left Complex.ofReal_zero).mul_right
    have hpde_n := weak_pde_complex hA_m ⟨CA, by linarith [hCA 0 0 0, norm_nonneg (A 0 0 0)], hCA⟩
      hs_m ⟨Cs, by linarith [hCs 0, norm_nonneg (s 0)], hCs⟩ hu₁ hg₁ hpde₁ ψ hψ_cd hψ_cs
    have hfd_ψ : ∀ p (i : Fin 2), fderiv ℝ ψ p (coordDir i) =
        ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * mollify n u₂ p +
        ((φ p : ℝ) : ℂ) * mollify n (fun y => g₂ y i) p := by
      intro p i
      have h1 : HasFDerivAt (fun q => ((φ q : ℝ) : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ φ p)) p :=
        Complex.ofRealCLM.hasFDerivAt.comp p (hφ_cd.differentiable (by simp) p).hasFDerivAt
      have h2 : HasFDerivAt (mollify n u₂) (fderiv ℝ (mollify n u₂) p) p :=
        (hm_cd.differentiable (by simp) p).hasFDerivAt
      have h3 : HasFDerivAt ψ
          (((φ p : ℝ) : ℂ) • fderiv ℝ (mollify n u₂) p +
            mollify n u₂ p • (Complex.ofRealCLM.comp (fderiv ℝ φ p))) p := h1.mul h2
      rw [h3.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      rw [fderiv_mollify_eq_mollify_weakGrad hu₂_loc hwg₂ n p i]
      ring
    have hsplit_ij : ∀ i j : Fin 2,
        ∫ p, A p i j * g₁ p j * fderiv ℝ ψ p (coordDir i) =
        (∫ p, (A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * mollify n u₂ p) +
        (∫ p, (A p i j * g₁ p j * ((φ p : ℝ) : ℂ)) * mollify n (fun y => g₂ y i) p) := by
      intro i j
      have hmul : (fun p => A p i j * g₁ p j * fderiv ℝ ψ p (coordDir i)) =
          fun p => (A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * mollify n u₂ p +
            (A p i j * g₁ p j * ((φ p : ℝ) : ℂ)) * mollify n (fun y => g₂ y i) p := by
        ext p; rw [hfd_ψ p i]; ring
      rw [hmul]
      obtain ⟨Km, hKm⟩ := (ProperSpace.isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
        hm_cd.continuous.continuousOn
      have hloc_g := locallyIntegrable_of_memLp_closedBall (hg₂ i)
      obtain ⟨Kmg, hKmg⟩ := (ProperSpace.isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
        (contDiff_mollify hloc_g n).continuous.continuousOn
      refine integral_add ?_ ?_
      · have heq : (fun p => (A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * mollify n u₂ p) =
            fun p => (A p i j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * mollify n u₂ p) * g₁ p j := by
          ext p; ring
        rw [heq]
        refine integrable_mul_bounded_compact (hg₁ j) (R := R) ?_
          ⟨CA * (max Mdφ 0 * ‖coordDir i‖) * max Km 0, fun p => ?_⟩ ?_
        · exact ((hA_m i j).aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp
              ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable).mul
            hm_cd.continuous.aestronglyMeasurable
        · by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
          · rw [norm_mul, norm_mul, Complex.norm_real]
            have h1 : ‖fderiv ℝ φ p (coordDir i)‖ ≤ max Mdφ 0 * ‖coordDir i‖ :=
              le_trans (ContinuousLinearMap.le_opNorm _ _)
                (mul_le_mul_of_nonneg_right (le_trans (hMdφ p) (le_max_left _ _)) (norm_nonneg _))
            exact mul_le_mul
              (mul_le_mul (hCA p i j) h1 (norm_nonneg _) (by positivity))
              (le_trans (hKm p hp) (le_max_left _ _))
              (norm_nonneg _) (by positivity)
          · have h0 : fderiv ℝ φ p = 0 := by
              by_contra hne
              exact hp (hR (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
            simp [h0]; positivity
        · intro p hp
          have h0 : fderiv ℝ φ p = 0 := by
            by_contra hne
            exact hp (hR (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
          simp [h0]
      · have heq : (fun p => (A p i j * g₁ p j * ((φ p : ℝ) : ℂ)) * mollify n (fun y => g₂ y i) p) =
            fun p => (A p i j * ((φ p : ℝ) : ℂ) * mollify n (fun y => g₂ y i) p) * g₁ p j := by
          ext p; ring
        rw [heq]
        refine integrable_mul_bounded_compact (hg₁ j) (R := R) ?_
          ⟨CA * max Mφ 0 * max Kmg 0, fun p => ?_⟩ ?_
        · exact ((hA_m i j).aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp hφ_cd.continuous).aestronglyMeasurable).mul
            (contDiff_mollify hloc_g n).continuous.aestronglyMeasurable
        · by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
          · rw [norm_mul, norm_mul, Complex.norm_real]
            exact mul_le_mul
              (mul_le_mul (hCA p i j) (le_trans (hMφ p) (le_max_left _ _)) (norm_nonneg _) (by positivity))
              (le_trans (hKmg p hp) (le_max_left _ _))
              (norm_nonneg _) (by positivity)
          · have h0 : φ p = 0 := by
              by_contra hne
              exact hp (hR (subset_tsupport φ hne))
            simp [h0]; positivity
        · intro p hp
          have h0 : φ p = 0 := by
            by_contra hne
            exact hp (hR (subset_tsupport φ hne))
          simp [h0]
    simp_rw [hsplit_ij, Finset.sum_add_distrib] at hpde_n
    have hu_eq : ∫ p, (k : ℂ) ^ 2 * s p * u₁ p * ψ p =
        ∫ p, ((k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ)) * mollify n u₂ p := by
      congr 1; ext p; simp [ψ]; ring
    rw [hu_eq] at hpde_n
    exact hpde_n
  have ht_all : Tendsto (fun n =>
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, (A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * mollify n u₂ p) +
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, (A p i j * g₁ p j * ((φ p : ℝ) : ℂ)) * mollify n (fun y => g₂ y i) p) -
      ∫ p, ((k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ)) * mollify n u₂ p)
      atTop (nhds (
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * u₂ p) +
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, A p i j * g₁ p j * ((φ p : ℝ) : ℂ) * g₂ p i) -
      ∫ p, (k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ) * u₂ p)) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ht1 i j).add
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ht2 i j)).sub ht3
  have ht_zero : Tendsto (fun n =>
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, (A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * mollify n u₂ p) +
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, (A p i j * g₁ p j * ((φ p : ℝ) : ℂ)) * mollify n (fun y => g₂ y i) p) -
      ∫ p, ((k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ)) * mollify n u₂ p)
      atTop (nhds 0) :=
    tendsto_const_nhds.congr fun n => (hseq_zero n).symm
  exact tendsto_nhds_unique ht_all ht_zero

lemma weak_flux_identity {A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ × ℝ → ℂ} {k : ℝ}
    {u₁ u₂ : ℝ × ℝ → ℂ} {g₁ g₂ : ℝ × ℝ → Fin 2 → ℂ}
    (hA_m : ∀ i j, Measurable (fun p => A p i j))
    (hA_b : ∃ C : ℝ, 0 ≤ C ∧ ∀ p i j, ‖A p i j‖ ≤ C)
    (hA_symm : ∀ p, (A p)ᵀ = A p)
    (hs_m : Measurable s) (hs_b : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖s p‖ ≤ C)
    (hu₁ : ∀ R : ℝ, MemLp u₁ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₁ : ∀ i R, MemLp (fun p => g₁ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₁ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₁ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₁ p i * ((φ p : ℝ) : ℂ))
    (hpde₁ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ)) = 0)
    (hu₂ : ∀ R : ℝ, MemLp u₂ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₂ : ∀ i R, MemLp (fun p => g₂ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₂ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₂ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₂ p i * ((φ p : ℝ) : ℂ))
    (hpde₂ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          A p i j * g₂ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * s p * u₂ p * ((φ p : ℝ) : ℂ)) = 0)
    (φ : ℝ × ℝ → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      ∫ p, A p i j * (u₁ p * g₂ p j - u₂ p * g₁ p j) * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = 0 := by
  have h12 := weak_bilinear_one hA_m hA_b hs_m hs_b hu₁ hg₁ hpde₁ hu₂ hg₂ hwg₂ φ hφ_cd hφ_cs
  have h21 := weak_bilinear_one hA_m hA_b hs_m hs_b hu₂ hg₂ hpde₂ hu₁ hg₁ hwg₁ φ hφ_cd hφ_cs
  have hsym_term :
      (∑ i : Fin 2, ∑ j : Fin 2, ∫ p, A p i j * g₁ p j * ((φ p : ℝ) : ℂ) * g₂ p i) =
      (∑ i : Fin 2, ∑ j : Fin 2, ∫ p, A p i j * g₂ p j * ((φ p : ℝ) : ℂ) * g₁ p i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext p
    have hAij : A p j i = A p i j := by
      have h1 := congr_fun (congr_fun (hA_symm p) i) j
      simpa [Matrix.transpose_apply] using h1
    rw [hAij]; ring
  have hpot_term :
      (∫ p, (k : ℂ) ^ 2 * s p * u₁ p * ((φ p : ℝ) : ℂ) * u₂ p) =
      (∫ p, (k : ℂ) ^ 2 * s p * u₂ p * ((φ p : ℝ) : ℂ) * u₁ p) := by
    congr 1; ext p; ring
  have hdiff :
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, A p i j * g₂ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * u₁ p) -
      (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ p, A p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * u₂ p) = 0 := by
    rw [hsym_term, hpot_term] at h12
    linear_combination h21 - h12
  rcases hA_b with ⟨CA, _, hCA⟩
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨Mdφ, hMdφ⟩ := (hφ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφ_cs.fderiv ℝ)
  have hint_prod : ∀ (u : ℝ × ℝ → ℂ) (g : ℝ × ℝ → Fin 2 → ℂ) (i j : Fin 2),
      (∀ R', MemLp u 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R'))) →
      (∀ R', MemLp (fun p => g p j) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R'))) →
      Integrable (fun p => A p i j * g p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * u p) volume := by
    intro u g i j hu hg
    have hm1 : MemLp (fun p => (A p i j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * g p j) 2 volume := by
      refine memLp_mul_bounded_compact hg (R := R) ?_ ⟨CA * (Mdφ * ‖coordDir i‖), fun p => ?_⟩ ?_
      · exact (hA_m i j).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real]
        have h1 : ‖fderiv ℝ φ p (coordDir i)‖ ≤ Mdφ * ‖coordDir i‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hMdφ p) (norm_nonneg _))
        exact mul_le_mul (hCA p i j) h1 (norm_nonneg _) (by positivity)
      · intro p hp
        have h0 : fderiv ℝ φ p = 0 := by
          by_contra hne
          exact hp (hR (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
        simp [h0]
    have hm2 : MemLp ((Metric.closedBall (0 : ℝ × ℝ) R).indicator u) 2 volume :=
      memLp_indicator_closedBall hu R
    have heq : (fun p => A p i j * g p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) * u p) =
        fun p => ((A p i j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) * g p j) *
          (Metric.closedBall (0 : ℝ × ℝ) R).indicator u p := by
      ext p
      by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
      · rw [Set.indicator_of_mem hp]; ring
      · have h0 : fderiv ℝ φ p = 0 := by
          by_contra hne
          exact hp (hR (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
        simp [h0]
    rw [heq]
    exact hm1.integrable_mul hm2
  rw [← Finset.sum_sub_distrib] at hdiff
  rw [← hdiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_sub (hint_prod u₁ g₂ i j hu₁ (hg₂ j)) (hint_prod u₂ g₁ i j hu₂ (hg₁ j))]
  congr 1; ext p; ring

lemma memLp_shift_x {d : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : ∀ R : ℝ, MemLp f 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R))) (R : ℝ) :
    MemLp (fun p : ℝ × ℝ => f (p.1 + d, p.2)) 2
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) := by
  have h1 := memLp_indicator_closedBall hf (max R 0 + |d|)
  have h2 : MemLp (fun p : ℝ × ℝ => (Metric.closedBall (0 : ℝ × ℝ) (max R 0 + |d|)).indicator
      f (p + (d, 0))) 2 volume :=
    h1.comp_measurePreserving (measurePreserving_add_right volume (d, 0))
  refine (h2.restrict (Metric.closedBall (0 : ℝ × ℝ) R)).ae_eq ?_
  show ∀ᵐ p ∂(volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)),
    (Metric.closedBall (0 : ℝ × ℝ) (max R 0 + |d|)).indicator f (p + (d, 0)) = f (p.1 + d, p.2)
  rw [ae_restrict_iff' measurableSet_closedBall]
  refine ae_of_all _ fun p hp => ?_
  have hmem : p + (d, 0) ∈ Metric.closedBall (0 : ℝ × ℝ) (max R 0 + |d|) := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hp ⊢
    have hdnorm : ‖((d, 0) : ℝ × ℝ)‖ = |d| := by simp [Prod.norm_def]
    calc ‖p + (d, 0)‖ ≤ ‖p‖ + ‖((d, 0) : ℝ × ℝ)‖ := norm_add_le _ _
      _ ≤ max R 0 + |d| := add_le_add (le_trans hp (le_max_left R 0)) hdnorm.le
  rw [Set.indicator_of_mem hmem]
  simp [Prod.add_def]

lemma weakGrad_quasiPeriodic {d α : ℝ} {u : ℝ × ℝ → ℂ} {g : ℝ × ℝ → Fin 2 → ℂ}
    (hq : IsQuasiPeriodic d α u)
    (hg : ∀ i R, MemLp (fun p => g p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g p i * ((φ p : ℝ) : ℂ))
    (j : Fin 2) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᵐ p ∂(volume.restrict K),
      g (p.1 + d, p.2) j = Complex.exp (Complex.I * α * d) * g p j := by
  let v : ℝ × ℝ → ℂ := fun p => g (p.1 + d, p.2) j - Complex.exp (Complex.I * α * d) * g p j
  have hv_mem : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)) :=
    fun R => (memLp_shift_x (hg j) R).sub ((hg j R).const_mul _)
  have hzero : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.univ → ∫ p, v p * (φ p : ℂ) = 0 := by
    intro φ hφ_cd hφ_cs _
    let φs : ℝ × ℝ → ℝ := fun p => φ (p - (d, 0))
    have hφs_cd : ContDiff ℝ (⊤ : ℕ∞) φs := hφ_cd.comp (contDiff_id.sub contDiff_const)
    have hφs_cs : HasCompactSupport φs := hφ_cs.comp_homeomorph (Homeomorph.subRight (d, 0))
    have hφs_fd : ∀ p, fderiv ℝ φs p (coordDir j) = fderiv ℝ φ (p - (d, 0)) (coordDir j) := by
      intro p
      have h1 : HasFDerivAt φ (fderiv ℝ φ (p - (d, 0))) (p - (d, 0)) :=
        (hφ_cd.differentiable (by simp) _).hasFDerivAt
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q - (d, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
        (hasFDerivAt_id p).sub_const (d, 0)
      have hcomp : HasFDerivAt φs ((fderiv ℝ φ (p - (d, 0))).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
        h1.comp p h2
      rw [hcomp.fderiv]; simp
    have hadd : ∀ p : ℝ × ℝ, p + (d, 0) = (p.1 + d, p.2) := fun ⟨x, z⟩ => by simp
    have hI1 : ∫ p : ℝ × ℝ, g (p.1 + d, p.2) j * (φ p : ℂ) =
        ∫ p : ℝ × ℝ, g p j * (φs p : ℂ) := by
      have h := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun p : ℝ × ℝ => g p j * (φ (p - (d, 0)) : ℂ)) (d, 0)
      simpa [φs, hadd] using h
    have hI2 : ∫ p : ℝ × ℝ, u p * ((fderiv ℝ φs p (coordDir j) : ℝ) : ℂ) =
        Complex.exp (Complex.I * α * d) * ∫ p : ℝ × ℝ, u p * ((fderiv ℝ φ p (coordDir j) : ℝ) : ℂ) := by
      have h := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun p : ℝ × ℝ => u p * ((fderiv ℝ φ (p - (d, 0)) (coordDir j) : ℝ) : ℂ)) (d, 0)
      have h1 : ∫ p : ℝ × ℝ, u p * ((fderiv ℝ φs p (coordDir j) : ℝ) : ℂ) =
          ∫ p : ℝ × ℝ, u (p + (d, 0)) * ((fderiv ℝ φ p (coordDir j) : ℝ) : ℂ) := by
        simp_rw [hφs_fd]
        simpa using h.symm
      rw [h1, ← integral_const_mul]
      congr 1; ext p
      rw [hadd p, hq p.1 p.2]; ring
    have heq_int : ∫ p : ℝ × ℝ, g (p.1 + d, p.2) j * (φ p : ℂ) =
        Complex.exp (Complex.I * α * d) * ∫ p : ℝ × ℝ, g p j * (φ p : ℂ) := by
      have h1 := hwg j φs hφs_cd hφs_cs
      have h2 := hwg j φ hφ_cd hφ_cs
      rw [hI1]
      have h1' : ∫ p, g p j * (φs p : ℂ) = -∫ p, u p * ((fderiv ℝ φs p (coordDir j) : ℝ) : ℂ) := by
        rw [h1, neg_neg]
      have h2' : ∫ p, g p j * (φ p : ℂ) = -∫ p, u p * ((fderiv ℝ φ p (coordDir j) : ℝ) : ℂ) := by
        rw [h2, neg_neg]
      rw [h1', h2', hI2]; ring
    obtain ⟨Rφ, hRφ⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    obtain ⟨Mφ, hMφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
    have hi1 : Integrable (fun p : ℝ × ℝ => g (p.1 + d, p.2) j * (φ p : ℂ)) volume := by
      have heq : (fun p : ℝ × ℝ => g (p.1 + d, p.2) j * (φ p : ℂ)) =
          fun p => (φ p : ℂ) * g (p.1 + d, p.2) j := by ext p; ring
      rw [heq]
      refine integrable_mul_bounded_compact (memLp_shift_x (hg j)) (R := Rφ)
        (Complex.continuous_ofReal.comp hφ_cd.continuous).aestronglyMeasurable
        ⟨Mφ, fun p => by simpa [Complex.norm_real] using hMφ p⟩ ?_
      intro p hp
      have h0 : φ p = 0 := by
        by_contra hne; exact hp (hRφ (subset_tsupport φ hne))
      simp [h0]
    have hi2 : Integrable (fun p : ℝ × ℝ => (Complex.exp (Complex.I * α * d) * g p j) * (φ p : ℂ)) volume := by
      have heq : (fun p : ℝ × ℝ => (Complex.exp (Complex.I * α * d) * g p j) * (φ p : ℂ)) =
          fun p => (Complex.exp (Complex.I * α * d) * (φ p : ℂ)) * g p j := by ext p; ring
      rw [heq]
      refine integrable_mul_bounded_compact (hg j) (R := Rφ)
        (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp hφ_cd.continuous).aestronglyMeasurable)
        ⟨‖Complex.exp (Complex.I * α * d)‖ * Mφ, fun p => by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hMφ p) (norm_nonneg _)⟩ ?_
      intro p hp
      have h0 : φ p = 0 := by
        by_contra hne; exact hp (hRφ (subset_tsupport φ hne))
      simp [h0]
    have hsub : (fun p => v p * (φ p : ℂ)) =
        fun p => g (p.1 + d, p.2) j * (φ p : ℂ) -
          (Complex.exp (Complex.I * α * d) * g p j) * (φ p : ℂ) := by
      ext p; simp [v]; ring
    rw [hsub, integral_sub hi1 hi2]
    have hmul : ∫ p : ℝ × ℝ, (Complex.exp (Complex.I * α * d) * g p j) * (φ p : ℂ) =
        Complex.exp (Complex.I * α * d) * ∫ p : ℝ × ℝ, g p j * (φ p : ℂ) := by
      rw [← integral_const_mul]; congr 1; ext p; ring
    rw [hmul, heq_int, sub_self]
  have hae := ae_eq_zero_on_compact_of_integral_mul_test_eq_zero hv_mem isOpen_univ hK
    (Set.subset_univ _) hzero
  filter_upwards [hae] with p hp
  exact sub_eq_zero.mp hp

/-! ### Smooth cutoff functions `χ(x)` and `η(z)` -/

noncomputable def phi0 (d x : ℝ) : ℝ := Real.smoothTransition (x / d)

noncomputable def chi (d x : ℝ) : ℝ := phi0 d x - phi0 d (x - d)

noncomputable def psiMinus (Z z : ℝ) : ℝ := Real.smoothTransition (z + (Z + 1))

noncomputable def psiPlus (Z z : ℝ) : ℝ := Real.smoothTransition (z - Z)

noncomputable def eta (Z z : ℝ) : ℝ := psiMinus Z z - psiPlus Z z

lemma contDiff_phi0 (d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (phi0 d) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const d)

lemma contDiff_chi (d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (chi d) :=
  (contDiff_phi0 d).sub ((contDiff_phi0 d).comp (contDiff_id.sub contDiff_const))

lemma contDiff_psiMinus (Z : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psiMinus Z) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

lemma contDiff_psiPlus (Z : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psiPlus Z) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma contDiff_eta (Z : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (eta Z) :=
  (contDiff_psiMinus Z).sub (contDiff_psiPlus Z)

lemma phi0_eq_zero {d x : ℝ} (hd : 0 < d) (hx : x ≤ 0) : phi0 d x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hd.le)

lemma phi0_eq_one {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) : phi0 d x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr hx)

lemma chi_eq_zero_of_notMem_Icc {d x : ℝ} (hd : 0 < d) (hx : x ∉ Set.Icc 0 (2 * d)) :
    chi d x = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · simp [chi, phi0_eq_zero hd hx.le, phi0_eq_zero hd (by linarith : x - d ≤ 0)]
  · simp [chi, phi0_eq_one hd (by linarith : d ≤ x), phi0_eq_one hd (by linarith : d ≤ x - d)]

lemma tsupport_chi_subset {d : ℝ} (hd : 0 < d) : tsupport (chi d) ⊆ Set.Icc 0 (2 * d) :=
  closure_minimal (fun x hx => by
    by_contra hnot
    exact hx (chi_eq_zero_of_notMem_Icc hd hnot)) isClosed_Icc

lemma hasCompactSupport_chi {d : ℝ} (hd : 0 < d) : HasCompactSupport (chi d) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (Set.Subset.trans (subset_tsupport _) (tsupport_chi_subset hd))

lemma deriv_phi0_eq_zero_of_notMem_Icc {d x : ℝ} (hd : 0 < d) (hx : x ∉ Set.Icc 0 d) :
    deriv (phi0 d) x = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · have hev : phi0 d =ᶠ[nhds x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => phi0_eq_zero hd (Set.mem_Iio.mp hy).le
    rw [hev.deriv_eq, deriv_const]
  · have hev : phi0 d =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => phi0_eq_one hd (Set.mem_Ioi.mp hy).le
    rw [hev.deriv_eq, deriv_const]

lemma deriv_chi_eq (d x : ℝ) : deriv (chi d) x = deriv (phi0 d) x - deriv (phi0 d) (x - d) := by
  have h1 : HasDerivAt (phi0 d) (deriv (phi0 d) x) x :=
    ((contDiff_phi0 d).differentiable (by simp) x).hasDerivAt
  have h2 : HasDerivAt (fun y => phi0 d (y - d)) (deriv (phi0 d) (x - d)) x := by
    have ha := ((contDiff_phi0 d).differentiable (by simp) (x - d)).hasDerivAt
    have hb : HasDerivAt (fun y : ℝ => y - d) 1 x := (hasDerivAt_id x).sub_const d
    have hc := ha.comp x hb
    simpa [Function.comp_def] using hc
  exact (h1.sub h2).deriv

lemma eta_eq_zero_of_notMem_Icc {Z z : ℝ} (hZ : 0 ≤ Z) (hz : z ∉ Set.Icc (-(Z + 1)) (Z + 1)) :
    eta Z z = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · simp [eta, psiMinus, psiPlus,
      Real.smoothTransition.zero_of_nonpos (by linarith : z + (Z + 1) ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : z - Z ≤ 0)]
  · simp [eta, psiMinus, psiPlus,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z + (Z + 1)),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z - Z)]

lemma hasCompactSupport_eta {Z : ℝ} (hZ : 0 ≤ Z) : HasCompactSupport (eta Z) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun z hz => by
    by_contra hnot
    exact hz (eta_eq_zero_of_notMem_Icc hZ hnot)

lemma deriv_psiMinus_eq_zero_of_notMem_Icc {Z z : ℝ} (hz : z ∉ Set.Icc (-(Z + 1)) (-Z)) :
    deriv (psiMinus Z) z = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · have hev : psiMinus Z =ᶠ[nhds z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun y hy =>
        Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hy])
    rw [hev.deriv_eq, deriv_const]
  · have hev : psiMinus Z =ᶠ[nhds z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun y hy =>
        Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.mp hy])
    rw [hev.deriv_eq, deriv_const]

lemma deriv_psiPlus_eq_zero_of_notMem_Icc {Z z : ℝ} (hz : z ∉ Set.Icc Z (Z + 1)) :
    deriv (psiPlus Z) z = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · have hev : psiPlus Z =ᶠ[nhds z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun y hy =>
        Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hy])
    rw [hev.deriv_eq, deriv_const]
  · have hev : psiPlus Z =ᶠ[nhds z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun y hy =>
        Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.mp hy])
    rw [hev.deriv_eq, deriv_const]

lemma deriv_eta_eq (Z z : ℝ) : deriv (eta Z) z = deriv (psiMinus Z) z - deriv (psiPlus Z) z :=
  ((contDiff_psiMinus Z).differentiable (by simp) z |>.hasDerivAt.sub
    ((contDiff_psiPlus Z).differentiable (by simp) z |>.hasDerivAt)).deriv

lemma hasCompactSupport_prod_mul {f g : ℝ → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : ℝ × ℝ => f p.1 * g p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact) fun p hp => ?_
  simp only [Function.mem_support, mul_ne_zero_iff] at hp
  exact ⟨subset_tsupport f hp.1, subset_tsupport g hp.2⟩

lemma fderiv_prod_cutoff (f g : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => f q.1 * g q.2) p (coordDir 0) = deriv f p.1 * g p.2 ∧
    fderiv ℝ (fun q : ℝ × ℝ => f q.1 * g q.2) p (coordDir 1) = f p.1 * deriv g p.2 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => f q.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    ((hf.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => g q.2)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g p.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hg.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p (hasFDerivAt_snd)
  have hm : HasFDerivAt (fun q : ℝ × ℝ => f q.1 * g q.2)
      (f p.1 • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g p.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        g p.2 • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f p.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) p := h1.mul h2
  rw [hm.fderiv]
  constructor <;> simp [coordDir, mul_comm]

lemma cutoff_reduction {d h k α : ℝ} (hd : 0 < d)
    {ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hm : IsReciprocalGratingMedium d h ε μ)
    {u₁ u₂ : ℝ × ℝ → ℂ} {g₁ g₂ : ℝ × ℝ → Fin 2 → ℂ}
    (hu₁ : ∀ R : ℝ, MemLp u₁ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₁ : ∀ i R, MemLp (fun p => g₁ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₁ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₁ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₁ p i * ((φ p : ℝ) : ℂ))
    (hpde₁ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          tmCoeff ε p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * tmPot μ p * u₁ p * ((φ p : ℝ) : ℂ)) = 0)
    (hq₁ : IsQuasiPeriodic d α u₁)
    (hu₂ : ∀ R : ℝ, MemLp u₂ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₂ : ∀ i R, MemLp (fun p => g₂ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₂ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₂ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₂ p i * ((φ p : ℝ) : ℂ))
    (hpde₂ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          tmCoeff ε p i j * g₂ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * tmPot μ p * u₂ p * ((φ p : ℝ) : ℂ)) = 0)
    (hq₂ : IsQuasiPeriodic d (-α) u₂) :
    let Z : ℝ := |h| + 2
    ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi d p.1 * deriv (psiMinus Z) p.2 : ℝ) : ℂ) =
    ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi d p.1 * deriv (psiPlus Z) p.2 : ℝ) : ℂ) := by
  intro Z
  have hZ : 0 ≤ Z := by positivity
  let φ : ℝ × ℝ → ℝ := fun p => chi d p.1 * eta Z p.2
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((contDiff_chi d).comp contDiff_fst).mul ((contDiff_eta Z).comp contDiff_snd)
  have hφ_cs : HasCompactSupport φ :=
    hasCompactSupport_prod_mul (hasCompactSupport_chi hd) (hasCompactSupport_eta hZ)
  have hflux := weak_flux_identity
    (tmCoeff_measurable hm.1) (tmCoeff_bounded hm.1) (tmCoeff_symm hm.1)
    (tmPot_measurable hm.2) (tmPot_bounded hm.2)
    hu₁ hg₁ hwg₁ hpde₁ hu₂ hg₂ hwg₂ hpde₂ φ hφ_cd hφ_cs
  rw [Fin.sum_univ_two] at hflux
  have hfd := fun p => fderiv_prod_cutoff (chi d) (eta Z) (contDiff_chi d) (contDiff_eta Z) p
  have hx_zero : ∑ j : Fin 2,
      ∫ p : ℝ × ℝ, tmCoeff ε p 0 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
        ((fderiv ℝ φ p (coordDir 0) : ℝ) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have heq_fd : (fun p : ℝ × ℝ => tmCoeff ε p 0 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
        ((fderiv ℝ φ p (coordDir 0) : ℝ) : ℂ)) =
      fun p => tmCoeff ε p 0 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
          ((deriv (phi0 d) p.1 * eta Z p.2 : ℝ) : ℂ) -
        tmCoeff ε p 0 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
          ((deriv (phi0 d) (p.1 - d) * eta Z p.2 : ℝ) : ℂ) := by
      ext p
      rw [(hfd p).1, deriv_chi_eq]
      push_cast; ring
    rw [heq_fd]
    have hint_half : ∀ (f : ℝ → ℝ), Continuous f → HasCompactSupport f →
        Integrable (fun p : ℝ × ℝ => tmCoeff ε p 0 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
          ((f p.1 * eta Z p.2 : ℝ) : ℂ)) volume := by
      intro f hf_cont hf_cs
      have hcs2 : HasCompactSupport (fun p : ℝ × ℝ => f p.1 * eta Z p.2) :=
        hasCompactSupport_prod_mul hf_cs (hasCompactSupport_eta hZ)
      obtain ⟨Rf, hRf⟩ := hcs2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
      have hcont2 : Continuous (fun p : ℝ × ℝ => f p.1 * eta Z p.2) :=
        (hf_cont.comp continuous_fst).mul ((contDiff_eta Z).continuous.comp continuous_snd)
      obtain ⟨Mf, hMf⟩ := hcont2.bounded_above_of_compact_support hcs2
      rcases tmCoeff_bounded hm.1 with ⟨CA, _, hCA⟩
      have hterm : ∀ (u : ℝ × ℝ → ℂ) (g : ℝ × ℝ → Fin 2 → ℂ),
          (∀ R', MemLp u 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R'))) →
          (∀ R', MemLp (fun p => g p j) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R'))) →
          Integrable (fun p : ℝ × ℝ => tmCoeff ε p 0 j * (u p * g p j) * ((f p.1 * eta Z p.2 : ℝ) : ℂ)) volume := by
        intro u g hu hg
        have hm1 : MemLp (fun p => (tmCoeff ε p 0 j * ((f p.1 * eta Z p.2 : ℝ) : ℂ)) * g p j) 2 volume := by
          refine memLp_mul_bounded_compact hg (R := Rf) ?_ ⟨CA * Mf, fun p => ?_⟩ ?_
          · exact (tmCoeff_measurable hm.1 0 j).aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp hcont2).aestronglyMeasurable
          · rw [norm_mul, Complex.norm_real]
            exact mul_le_mul (hCA p 0 j) (hMf p) (norm_nonneg _) (by positivity)
          · intro p hp
            have h0 : f p.1 * eta Z p.2 = 0 := by
              by_contra hne; exact hp (hRf (subset_tsupport _ hne))
            simp [h0]
        have hm2 := memLp_indicator_closedBall hu Rf
        have heq2 : (fun p : ℝ × ℝ => tmCoeff ε p 0 j * (u p * g p j) * ((f p.1 * eta Z p.2 : ℝ) : ℂ)) =
            fun p => ((tmCoeff ε p 0 j * ((f p.1 * eta Z p.2 : ℝ) : ℂ)) * g p j) *
              (Metric.closedBall (0 : ℝ × ℝ) Rf).indicator u p := by
          ext p
          by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) Rf
          · rw [Set.indicator_of_mem hp]; ring
          · have h0 : f p.1 * eta Z p.2 = 0 := by
              by_contra hne; exact hp (hRf (subset_tsupport _ hne))
            simp [h0]
        rw [heq2]; exact hm1.integrable_mul hm2
      have hsplit : (fun p : ℝ × ℝ => tmCoeff ε p 0 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
            ((f p.1 * eta Z p.2 : ℝ) : ℂ)) =
          fun p => tmCoeff ε p 0 j * (u₁ p * g₂ p j) * ((f p.1 * eta Z p.2 : ℝ) : ℂ) -
            tmCoeff ε p 0 j * (u₂ p * g₁ p j) * ((f p.1 * eta Z p.2 : ℝ) : ℂ) := by
        ext p; ring
      rw [hsplit]
      exact (hterm u₁ g₂ hu₁ (hg₂ j)).sub (hterm u₂ g₁ hu₂ (hg₁ j))
    have hdphi_cont : Continuous (deriv (phi0 d)) := (contDiff_phi0 d).continuous_deriv (by simp)
    have hdphi_cs : HasCompactSupport (deriv (phi0 d)) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
        by_contra hnot; exact hx (deriv_phi0_eq_zero_of_notMem_Icc hd hnot)
    rw [integral_sub (hint_half _ hdphi_cont hdphi_cs)
      (hint_half (fun x => deriv (phi0 d) (x - d)) (hdphi_cont.comp (continuous_id.sub continuous_const))
        (hdphi_cs.comp_homeomorph (Homeomorph.subRight d)))]
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun p : ℝ × ℝ => tmCoeff ε p 0 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
        ((deriv (phi0 d) (p.1 - d) * eta Z p.2 : ℝ) : ℂ)) (d, 0)
    rw [← hshift]
    set K0 : Set (ℝ × ℝ) := Set.Icc 0 d ×ˢ Set.Icc (-(Z + 1)) (Z + 1)
    have hK0 : IsCompact K0 := isCompact_Icc.prod isCompact_Icc
    have hg1_per := weakGrad_quasiPeriodic hq₁ hg₁ hwg₁ j hK0
    have hg2_per := weakGrad_quasiPeriodic hq₂ hg₂ hwg₂ j hK0
    rw [ae_restrict_iff' hK0.measurableSet] at hg1_per hg2_per
    have hcongr : ∫ p : ℝ × ℝ,
        tmCoeff ε (p + (d, 0)) 0 j * (u₁ (p + (d, 0)) * g₂ (p + (d, 0)) j -
          u₂ (p + (d, 0)) * g₁ (p + (d, 0)) j) *
        ((deriv (phi0 d) ((p + (d, 0)).1 - d) * eta Z (p + (d, 0)).2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ,
        tmCoeff ε p 0 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
        ((deriv (phi0 d) p.1 * eta Z p.2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hg1_per, hg2_per] with p hp1 hp2
      simp only [Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right]
      by_cases hpK : p ∈ K0
      · have hA : tmCoeff ε (p.1 + d, p.2) 0 j = tmCoeff ε p 0 j := by
          rw [tmCoeff_periodic hm.1]
        have hu1s : u₁ (p.1 + d, p.2) = Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) * u₁ p := hq₁ p.1 p.2
        have hu2s : u₂ (p.1 + d, p.2) = Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ)) * u₂ p := hq₂ p.1 p.2
        have hg1s : g₁ (p.1 + d, p.2) j = Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) * g₁ p j := hp1 hpK
        have hg2s : g₂ (p.1 + d, p.2) j = Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ)) * g₂ p j := hp2 hpK
        have hexp1 : Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) *
            Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ)) = 1 := by
          rw [← Complex.exp_add]
          have : Complex.I * (α : ℂ) * (d : ℂ) + Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ) = 0 := by
            push_cast; ring
          rw [this, Complex.exp_zero]
        have hp_add : p + (d, 0) = (p.1 + d, p.2) := Prod.ext rfl (add_zero p.2)
        rw [hp_add, hA, hu1s, hu2s, hg1s, hg2s]
        have hbr : (Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) * u₁ p) *
              (Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ)) * g₂ p j) -
            (Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ)) * u₂ p) *
              (Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) * g₁ p j) =
            u₁ p * g₂ p j - u₂ p * g₁ p j := by
          calc _ = (Complex.exp (Complex.I * (α : ℂ) * (d : ℂ)) *
                      Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (d : ℂ))) *
                    (u₁ p * g₂ p j - u₂ p * g₁ p j) := by ring
            _ = u₁ p * g₂ p j - u₂ p * g₁ p j := by rw [hexp1, one_mul]
        rw [hbr]
      · simp only [K0, Set.mem_prod, not_and_or] at hpK
        rcases hpK with hx | hz
        · simp [deriv_phi0_eq_zero_of_notMem_Icc hd hx]
        · simp [eta_eq_zero_of_notMem_Icc hZ hz]
    rw [hcongr, sub_self]
  rw [hx_zero, zero_add] at hflux
  have hvac : ∀ j : Fin 2,
      (fun p : ℝ × ℝ => tmCoeff ε p 1 j * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
        ((fderiv ℝ φ p (coordDir 1) : ℝ) : ℂ)) =
      fun p => ((1 : Matrix (Fin 2) (Fin 2) ℂ) 1 j) * (u₁ p * g₂ p j - u₂ p * g₁ p j) *
        ((chi d p.1 * deriv (eta Z) p.2 : ℝ) : ℂ) := by
    intro j; ext p
    rw [(hfd p).2]
    by_cases hz : h < |p.2|
    · rw [tmCoeff_vacuum hm.1 hz]
    · have hzm : deriv (psiMinus Z) p.2 = 0 := deriv_psiMinus_eq_zero_of_notMem_Icc (by
        intro hmem
        have : h < |p.2| := by
          have h1 : p.2 ≤ -Z := hmem.2
          have h2 : |h| < -p.2 := by linarith
          have h3 : -p.2 ≤ |p.2| := neg_le_abs p.2
          linarith [le_abs_self h]
        exact hz this)
      have hzp : deriv (psiPlus Z) p.2 = 0 := deriv_psiPlus_eq_zero_of_notMem_Icc (by
        intro hmem
        have : h < |p.2| := by
          have h1 : Z ≤ p.2 := hmem.1
          have h2 : |h| < p.2 := by linarith
          have h3 : p.2 ≤ |p.2| := le_abs_self p.2
          linarith [le_abs_self h]
        exact hz this)
      simp [deriv_eta_eq, hzm, hzp]
  simp_rw [hvac, Fin.sum_univ_two] at hflux
  simp only [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq,
    zero_mul, one_mul, integral_zero, zero_add] at hflux
  have hint_z : ∀ (ψ : ℝ → ℝ), Continuous ψ → HasCompactSupport ψ →
      Integrable (fun p : ℝ × ℝ => (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) *
        ((chi d p.1 * ψ p.2 : ℝ) : ℂ)) volume := by
    intro ψ hψ_cont hψ_cs
    have hcs2 : HasCompactSupport (fun p : ℝ × ℝ => chi d p.1 * ψ p.2) :=
      hasCompactSupport_prod_mul (hasCompactSupport_chi hd) hψ_cs
    obtain ⟨Rψ, hRψ⟩ := hcs2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    have hcont2 : Continuous (fun p : ℝ × ℝ => chi d p.1 * ψ p.2) :=
      ((contDiff_chi d).continuous.comp continuous_fst).mul (hψ_cont.comp continuous_snd)
    obtain ⟨Mψ, hMψ⟩ := hcont2.bounded_above_of_compact_support hcs2
    have hterm : ∀ (u : ℝ × ℝ → ℂ) (g : ℝ × ℝ → Fin 2 → ℂ),
        (∀ R', MemLp u 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R'))) →
        (∀ R', MemLp (fun p => g p 1) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R'))) →
        Integrable (fun p : ℝ × ℝ => (u p * g p 1) * ((chi d p.1 * ψ p.2 : ℝ) : ℂ)) volume := by
      intro u g hu hg
      have hm1 : MemLp (fun p => ((chi d p.1 * ψ p.2 : ℝ) : ℂ) * g p 1) 2 volume := by
        refine memLp_mul_bounded_compact hg (R := Rψ)
          (Complex.continuous_ofReal.comp hcont2).aestronglyMeasurable
          ⟨Mψ, fun p => by simpa [Complex.norm_real] using hMψ p⟩ ?_
        intro p hp
        have h0 : chi d p.1 * ψ p.2 = 0 := by
          by_contra hne; exact hp (hRψ (subset_tsupport _ hne))
        simp [h0]
      have hm2 := memLp_indicator_closedBall hu Rψ
      have heq2 : (fun p : ℝ × ℝ => (u p * g p 1) * ((chi d p.1 * ψ p.2 : ℝ) : ℂ)) =
          fun p => (((chi d p.1 * ψ p.2 : ℝ) : ℂ) * g p 1) *
            (Metric.closedBall (0 : ℝ × ℝ) Rψ).indicator u p := by
        ext p
        by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) Rψ
        · rw [Set.indicator_of_mem hp]; ring
        · have h0 : chi d p.1 * ψ p.2 = 0 := by
            by_contra hne; exact hp (hRψ (subset_tsupport _ hne))
          simp [h0]
      rw [heq2]; exact hm1.integrable_mul hm2
    have hsplit : (fun p : ℝ × ℝ => (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi d p.1 * ψ p.2 : ℝ) : ℂ)) =
        fun p => (u₁ p * g₂ p 1) * ((chi d p.1 * ψ p.2 : ℝ) : ℂ) -
          (u₂ p * g₁ p 1) * ((chi d p.1 * ψ p.2 : ℝ) : ℂ) := by ext p; ring
    rw [hsplit]
    exact (hterm u₁ g₂ hu₁ (hg₂ 1)).sub (hterm u₂ g₁ hu₂ (hg₁ 1))
  have hcs_m : HasCompactSupport (deriv (psiMinus Z)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun z hz => by
      by_contra hnot; exact hz (deriv_psiMinus_eq_zero_of_notMem_Icc hnot)
  have hcs_p : HasCompactSupport (deriv (psiPlus Z)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun z hz => by
      by_contra hnot; exact hz (deriv_psiPlus_eq_zero_of_notMem_Icc hnot)
  have hsplit_eta : (fun p : ℝ × ℝ => (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) *
        ((chi d p.1 * deriv (eta Z) p.2 : ℝ) : ℂ)) =
      fun p => (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi d p.1 * deriv (psiMinus Z) p.2 : ℝ) : ℂ) -
        (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi d p.1 * deriv (psiPlus Z) p.2 : ℝ) : ℂ) := by
    ext p; rw [deriv_eta_eq]; push_cast; ring
  rw [hsplit_eta, integral_sub
    (hint_z _ ((contDiff_psiMinus Z).continuous_deriv (by simp)) hcs_m)
    (hint_z _ ((contDiff_psiPlus Z).continuous_deriv (by simp)) hcs_p)] at hflux
  exact sub_eq_zero.mp hflux

end WeakVacuumFluxProof

open MeasureTheory Matrix Arxivphysics_0610143 WeakVacuumFluxProof

theorem solution (d k h α : ℝ) (hd : 0 < d)
    (ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ) (hm : IsReciprocalGratingMedium d h ε μ)
    (u₁ u₂ : ℝ × ℝ → ℂ) (g₁ g₂ : ℝ × ℝ → Fin 2 → ℂ)
    (hu₁ : ∀ R : ℝ, MemLp u₁ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₁ : ∀ i R, MemLp (fun p => g₁ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₁ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₁ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₁ p i * ((φ p : ℝ) : ℂ))
    (hpde₁ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          tmCoeff ε p i j * g₁ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * tmPot μ p * u₁ p * ((φ p : ℝ) : ℂ)) = 0)
    (hq₁ : IsQuasiPeriodic d α u₁)
    (hu₂ : ∀ R : ℝ, MemLp u₂ 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hg₂ : ∀ i R, MemLp (fun p => g₂ p i) 2 (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) R)))
    (hwg₂ : ∀ (i : Fin 2) (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, u₂ p * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ) = -∫ p, g₂ p i * ((φ p : ℝ) : ℂ))
    (hpde₂ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ p, ((∑ i : Fin 2, ∑ j : Fin 2,
          tmCoeff ε p i j * g₂ p j * ((fderiv ℝ φ p (coordDir i) : ℝ) : ℂ)) -
        (k : ℂ) ^ 2 * tmPot μ p * u₂ p * ((φ p : ℝ) : ℂ)) = 0)
    (hq₂ : IsQuasiPeriodic d (-α) u₂) :
    let Z : ℝ := |h| + 2
    let chi : ℝ → ℝ := fun x => Real.smoothTransition (x / d) - Real.smoothTransition ((x - d) / d)
    let psiMinus : ℝ → ℝ := fun z => Real.smoothTransition (z + (Z + 1))
    let psiPlus : ℝ → ℝ := fun z => Real.smoothTransition (z - Z)
    ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi p.1 * deriv psiMinus p.2 : ℝ) : ℂ) =
    ∫ p : ℝ × ℝ, (u₁ p * g₂ p 1 - u₂ p * g₁ p 1) * ((chi p.1 * deriv psiPlus p.2 : ℝ) : ℂ) :=
  cutoff_reduction hd hm hu₁ hg₁ hwg₁ hpde₁ hq₁ hu₂ hg₂ hwg₂ hpde₂ hq₂
