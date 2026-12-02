-- Prove2me | solution 1 for DeGiorgi.linfty_subsolution_Moser_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:11.191163+00:00
-- url     : https://prove2.me/submissions/6fcdb041-3b41-43af-b05a-d5ea3b1944c0

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_3a.hex_d5.Thm_DeGiorgi_affine_preimage_ball_mul
import Theorems.hex_1f.hex_e6.Thm_DeGiorgi_affine_scale_measure_ne_zero
import Theorems.hex_7c.hex_7e.Thm_DeGiorgi_linfty_subsolution_Moser
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_rescaleToUnitBall_isSubsolution
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d] in
private lemma inverse_affine_preimage_ball_mul
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    (fun x : E => R⁻¹ • (x - x₀)) ⁻¹' Metric.ball (0 : E) ρ = Metric.ball x₀ (R * ρ) := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · intro hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at hx
    exact (inv_mul_lt_iff₀ hR).1 hx
  · intro hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (inv_mul_lt_iff₀ hR).2 hx
omit [NeZero d] in
private lemma inverse_affine_map_restrict_ball_mul
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    Measure.map (fun x : E => R⁻¹ • (x - x₀))
        (volume.restrict (Metric.ball x₀ (R * ρ))) =
      ENNReal.ofReal (|R⁻¹ ^ Module.finrank ℝ E|⁻¹) •
        (volume.restrict (Metric.ball (0 : E) ρ)) := by
  let S : E → E := fun x => R⁻¹ • (x - x₀)
  have hmeas : Measurable S :=
    (measurable_const_smul R⁻¹).comp (measurable_id.sub measurable_const)
  have hrestrict :
      Measure.map S (volume.restrict (Metric.ball x₀ (R * ρ))) =
        (Measure.map S volume).restrict (Metric.ball (0 : E) ρ) := by
    simpa [S, inverse_affine_preimage_ball_mul (d := d) (x₀ := x₀) (R := R) (ρ := ρ) hR] using
      (Measure.restrict_map (μ := volume) (f := S) hmeas
        (s := Metric.ball (0 : E) ρ) measurableSet_ball).symm
  calc
    Measure.map S (volume.restrict (Metric.ball x₀ (R * ρ)))
        = (Measure.map S volume).restrict (Metric.ball (0 : E) ρ) := hrestrict
    _ = (ENNReal.ofReal (|R⁻¹ ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E)).restrict
          (Metric.ball (0 : E) ρ) := by
            have hmap :
                Measure.map S (volume : Measure E) =
                  ENNReal.ofReal (|R⁻¹ ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E) := by
              rw [show S = (fun z : E => R⁻¹ • z) ∘ (fun z : E => (-x₀) + z) from by
                  ext z
                  simp [S, sub_eq_add_neg, add_comm]]
              rw [← Measure.map_map (measurable_const_smul R⁻¹) (measurable_const_add (-x₀))]
              rw [(measurePreserving_add_left volume (-x₀)).map_eq]
              simpa [abs_inv] using
                (Measure.map_addHaar_smul (μ := (volume : Measure E))
                  (r := R⁻¹) (inv_ne_zero hR.ne'))
            rw [hmap]
    _ = ENNReal.ofReal (|R⁻¹ ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball (0 : E) ρ)) := by
            rw [Measure.restrict_smul]
omit [NeZero d] in
private lemma integrableOn_rescaleToUnitBall_iff
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) {f : E → ℝ} :
    IntegrableOn (fun z => f (x₀ + R • z)) (Metric.ball (0 : E) ρ) volume ↔
      IntegrableOn f (Metric.ball x₀ (R * ρ)) volume := by
  let T : E → E := fun z => x₀ + R • z
  have hT_emb : MeasurableEmbedding T :=
    ((MeasurableEquiv.addLeft x₀).measurableEmbedding).comp
      ((Homeomorph.smulOfNeZero R hR.ne').toMeasurableEquiv.measurableEmbedding)
  have hiff :
      IntegrableOn (fun z => f (x₀ + R • z)) (Metric.ball (0 : E) ρ) volume ↔
        IntegrableOn f (Metric.ball x₀ (R * ρ)) (Measure.map T volume) := by
    have hmap_iff :=
      hT_emb.integrableOn_map_iff (μ := volume) (s := Metric.ball x₀ (R * ρ)) (f := f)
    simpa [T, Function.comp_def, affine_preimage_ball_mul (d := d) (x₀ := x₀) (R := R) (ρ := ρ) hR] using
      hmap_iff.symm
  have hsmul :
      IntegrableOn f (Metric.ball x₀ (R * ρ)) (Measure.map T volume) ↔
        IntegrableOn f (Metric.ball x₀ (R * ρ)) volume := by
    rw [show Measure.map T volume =
        ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E) from by
          rw [show T = (fun z : E => x₀ + z) ∘ (fun z : E => R • z) from rfl]
          rw [← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R)]
          rw [Measure.map_addHaar_smul volume hR.ne']
          rw [Measure.map_smul, (measurePreserving_add_left volume x₀).map_eq, abs_inv]]
    rw [IntegrableOn, Measure.restrict_smul]
    exact integrable_smul_measure (affine_scale_measure_ne_zero (d := d) hR) ENNReal.ofReal_ne_top
  exact hiff.trans hsmul
omit [NeZero d] in
private lemma integral_comp_affine_ball
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) (f : E → ℝ) :
    ∫ z in Metric.ball (0 : E) ρ, f (x₀ + R • z) =
      (R ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball x₀ (R * ρ), f x := by
  open scoped Pointwise in
  have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (x₀ + x))
    (Metric.ball (0 : E) ρ) hR
  rw [show R • Metric.ball (0 : E) ρ = Metric.ball (0 : E) (R * ρ) from by
      rw [_root_.smul_ball hR.ne' (0 : E) ρ]
      simp [Real.norm_of_nonneg hR.le]] at hscale
  rw [hscale]
  congr 1
  rw [show Metric.ball x₀ (R * ρ) = (x₀ + ·) '' Metric.ball (0 : E) (R * ρ) from by
      ext x
      constructor
      · intro hx
        refine ⟨x - x₀, ?_, ?_⟩
        · simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
            using hx
        · abel_nf
      · rintro ⟨y, hy, rfl⟩
        simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          using hy]
  exact ((measurePreserving_add_left volume x₀).setIntegral_image_emb
            (MeasurableEquiv.addLeft x₀).measurableEmbedding f (Metric.ball (0 : E) (R * ρ))).symm
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p₀) (Metric.ball x₀ R) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2 : ℝ))),
      |max (u x) 0| ^ p₀ ≤
        C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
          (p₀ / (p₀ - 1)) ^ (d : ℝ) *
          ((R ^ Module.finrank ℝ E)⁻¹ *
            ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
  let uR : E → ℝ := rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u
  let AR : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1) :=
    rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A
  have hsubR : IsSubsolution AR.1 uR := by
    change IsSubsolution
      (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A.1)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
    exact rescaleToUnitBall_isSubsolution (d := d) (x₀ := x₀) (R := R) hR A.1 hsub
  have hIntR :
      IntegrableOn (fun z => |max (uR z) 0| ^ p₀) (Metric.ball (0 : E) 1) volume := by
    dsimp [uR]
    have hposInt' :
        IntegrableOn (fun x => |max (u x) 0| ^ p₀) (Metric.ball x₀ (R * (1 : ℝ))) volume := by
      simpa using hposInt
    exact (integrableOn_rescaleToUnitBall_iff
      (d := d) (x₀ := x₀) (R := R) (ρ := (1 : ℝ)) hR
      (f := fun x => |max (u x) 0| ^ p₀)).2 hposInt'
  have hInt_eq :
      ∫ z in Metric.ball (0 : E) 1, |max (uR z) 0| ^ p₀ ∂volume =
        (R ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume := by
    simpa [uR, rescaleToUnitBall] using integral_comp_affine_ball
      (d := d) (x₀ := x₀) (R := R) (ρ := (1 : ℝ)) hR
      (fun x => |max (u x) 0| ^ p₀)
  have hunit :
      ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        |max (u (x₀ + R • z)) 0| ^ p₀ ≤
          C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            ((R ^ Module.finrank ℝ E)⁻¹ *
              ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
    have hbase := linfty_subsolution_Moser (d := d) hd AR hp₀ hsubR hIntR
    rw [hInt_eq] at hbase
    simpa [uR, AR, rescaleToUnitBall, rescaleNormalizedCoeffToUnitBall, rescaleCoeffToUnitBall] using hbase
  have hRhalf : R * (1 / 2 : ℝ) = R / 2 := by
    ring
  have hmap_half :
      Measure.map (fun x : E => R⁻¹ • (x - x₀))
        (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))) =
      ENNReal.ofReal (|R⁻¹ ^ Module.finrank ℝ E|⁻¹) •
        (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) := by
    simpa [hRhalf, div_eq_mul_inv] using
      inverse_affine_map_restrict_ball_mul
        (d := d) (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR
  have hscaled :
      ∀ᵐ z ∂ ENNReal.ofReal (|R⁻¹ ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        |max (u (x₀ + R • z)) 0| ^ p₀ ≤
          C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            ((R ^ Module.finrank ℝ E)⁻¹ *
              ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
    rw [ae_iff]
    rw [Measure.smul_apply]
    rw [ae_iff] at hunit
    rw [hunit]
    simp
  have hmap_event :
      ∀ᵐ z ∂ Measure.map (fun x : E => R⁻¹ • (x - x₀))
          (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))),
        |max (u (x₀ + R • z)) 0| ^ p₀ ≤
          C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            ((R ^ Module.finrank ℝ E)⁻¹ *
              ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
    rw [hmap_half]
    exact hscaled
  have htarget :
      ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2 : ℝ))),
        |max (u (x₀ + R • (R⁻¹ • (x - x₀)))) 0| ^ p₀ ≤
          C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            ((R ^ Module.finrank ℝ E)⁻¹ *
              ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by
    exact ae_of_ae_map
      (((measurable_const_smul R⁻¹).comp (measurable_id.sub measurable_const)).aemeasurable)
      hmap_event
  filter_upwards [htarget] with x hx
  have hcancel : x₀ + R • (R⁻¹ • (x - x₀)) = x := by
    calc
      x₀ + R • (R⁻¹ • (x - x₀)) = x₀ + (R * R⁻¹) • (x - x₀) := by
        rw [smul_smul]
      _ = x₀ + (1 : ℝ) • (x - x₀) := by
        simp [hR.ne']
      _ = x := by
        simp
  simpa [hcancel] using hx
end DeGiorgi
