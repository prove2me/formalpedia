-- Prove2me | solution 1 for DeGiorgi.superPowerCutoffFwd_memW1p_energy_of_supersolution_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:19:46.448732+00:00
-- url     : https://prove2.me/submissions/3d245073-591a-438b-a035-d88555f6d877

import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
import Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
import Theorems.hex_18.hex_ff.Thm_DeGiorgi_superExactFwd_energy_mainBall
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_d2.hex_21.Thm_DeGiorgi_HasWeakPartialDeriv_of_eLpNormApprox_p
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_46.hex_7f.Thm_DeGiorgi_abs_fderiv_apply_le_norm_fderiv
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_d9.hex_ee.Thm_DeGiorgi_one_add_power_half_memLp_on_ball
import Theorems.hex_9d.hex_79.Thm_DeGiorgi_one_add_rpow_integrableOn_ball
import Theorems.hex_1a.hex_cf.Thm_DeGiorgi_power_half_memLp_of_integrableOn
import Theorems.hex_79.hex_d6.Thm_DeGiorgi_superEpsSeq_le_one
import Theorems.hex_6a.hex_0e.Thm_DeGiorgi_superEpsSeq_pos
import Theorems.hex_a4.hex_49.Thm_DeGiorgi_superExactFwd_deriv_tendsto
import Theorems.hex_67.hex_88.Thm_DeGiorgi_superExactFwd_power_sq_of_pos
import Theorems.hex_e4.hex_80.Thm_DeGiorgi_superExactFwd_rhs_dom_on_ball
import Theorems.hex_65.hex_0c.Thm_DeGiorgi_superExactFwd_rhs_tendsto
import Theorems.hex_db.hex_f1.Thm_DeGiorgi_superExactFwd_shiftPow_integrableOn_ball
import Theorems.hex_2b.hex_47.Thm_DeGiorgi_superExactPowerCutoffWitness_grad
import Theorems.hex_d5.hex_10.Thm_DeGiorgi_superExactPowerCutoff_tendsto_powerCutoffFwd_of_pos
import Theorems.hex_07.hex_bd.Thm_DeGiorgi_superExactShiftPow_comp_aemeasurable
import Theorems.hex_25.hex_f2.Thm_DeGiorgi_superExactShiftPow_le_one_add_rpow_of_pos
import Theorems.hex_db.hex_89.Thm_DeGiorgi_superExactShiftPow_nonneg
import Theorems.hex_a5.hex_e5.Thm_DeGiorgi_superExactShiftPow_tendsto_rpow_of_pos
import Theorems.hex_ef.hex_4b.Thm_DeGiorgi_superExactShiftReg_deriv_le_rpow_of_pos
import Theorems.hex_0b.hex_34.Thm_DeGiorgi_super_tendsto_eLpNorm_zero_of_dominated
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (superPowerCutoffFwd (d := d) η u p) (Metric.ball (0 : E) s),
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |u x| ^ p ∂volume := by
  classical
  let Ω : Set E := Metric.ball (0 : E) s
  let μ : Measure E := volume.restrict Ω
  let hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1) :=
    DeGiorgi.MemW1p.someWitness hsuper.1
  let hu : MemW1pWitness 2 u Ω :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  let f : E → ℝ := superPowerCutoffFwd (d := d) η u p
  let fn : ℕ → E → ℝ :=
    fun n => superExactPowerCutoff η u (superEpsSeq n) (p / 2)
  have ha_pow : p / 2 < 1 := by linarith
  let wfnBig : ∀ n : ℕ, MemW1pWitness 2 (fun x => fn n x) (Metric.ball (0 : E) 1) := fun n => by
    dsimp [fn]
    exact
      superExactPowerCutoffWitness
        (d := d) (u := u) (η := η) (ε := superEpsSeq n) (a := p / 2)
        (s := s) (Cη := Cη) (superEpsSeq_pos n) ha_pow hu1 hη hη_bound hη_grad_bound
        hη_sub_ball
  let wfn : ∀ n : ℕ, MemW1pWitness 2 (fun x => fn n x) Ω := fun n =>
    (wfnBig n).restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  let Hhalf : E → ℝ := fun x => |u x| ^ (p / 2)
  let Hdom : E → ℝ := fun x => 1 + Hhalf x
  let I : ℝ := ∫ x in Ω, |u x| ^ p ∂volume
  let J : ℝ := ∫ x in Ω, (1 + |u x| ^ p) ∂volume
  have hΩ_sub : Ω ⊆ Metric.ball (0 : E) 1 := Metric.ball_subset_ball hs1
  have hCη_nonneg : 0 ≤ Cη := by
    exact le_trans (norm_nonneg _) (hη_grad_bound (0 : E))
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hJ_nonneg : 0 ≤ J := by
    dsimp [J]
    exact integral_nonneg fun _ => by positivity
  have hp_half_nonneg : 0 ≤ p / 2 := by linarith
  have hp_half_le_one : p / 2 ≤ 1 := by linarith
  have hHhalf_memLp : MemLp Hhalf 2 μ := by
    simpa [Hhalf, μ, Ω] using
      (power_half_memLp_of_integrableOn (Ω := Ω) (u := u) (p := p)
        hp.le hu (by simpa [Ω] using hpInt))
  have hHdom_memLp : MemLp Hdom 2 μ := by
    simpa [Hdom, Hhalf, μ, Ω] using
      (one_add_power_half_memLp_on_ball (u := u) (p := p) (s := s)
        hp.le hs hu (by simpa [Ω] using hpInt))
  have hf_memLp : MemLp f 2 μ := by
    refine hHhalf_memLp.of_le ?_ ?_
    · have hpow_meas : AEStronglyMeasurable Hhalf μ := hHhalf_memLp.aestronglyMeasurable
      change AEStronglyMeasurable (fun x => η x * Hhalf x) μ
      exact hη.continuous.aestronglyMeasurable.mul hpow_meas
    · filter_upwards with x
      calc
        ‖f x‖ = |η x| * ‖Hhalf x‖ := by
          simp [f, Hhalf, superPowerCutoffFwd, norm_mul]
        _ ≤ 1 * ‖Hhalf x‖ := by
          exact mul_le_mul_of_nonneg_right (hη_bound x) (norm_nonneg _)
        _ = ‖Hhalf x‖ := by ring
  have hfn_tendsto_ae :
      ∀ᵐ x ∂μ, Filter.Tendsto (fun n => fn n x) Filter.atTop (nhds (f x)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact
      superExactPowerCutoff_tendsto_powerCutoffFwd_of_pos (u := u) (η := η)
        (p := p) (x := x) (hu_pos x (hΩ_sub hx))
  have hfn_fun_memLp :
      ∀ n, MemLp (fun x => fn n x - f x) 2 μ := by
    intro n
    exact (wfn n).memLp.sub hf_memLp
  have hfn_meas : ∀ n, AEStronglyMeasurable (fun x => fn n x - f x) μ := by
    intro n
    exact (hfn_fun_memLp n).aestronglyMeasurable
  have htwo_Hdom_memLp : MemLp (fun x => 2 * Hdom x) 2 μ := by
    simpa [Hdom, Hhalf, mul_assoc, mul_left_comm, mul_comm] using
      hHdom_memLp.const_mul (2 : ℝ)
  have hfn_dom :
      ∀ n, ∀ᵐ x ∂μ, |fn n x - f x| ≤ 2 * Hdom x := by
    intro n
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hux : 0 < u x := hu_pos x (hΩ_sub hx)
    have hshift_nonneg :
        0 ≤ superExactShiftPow (superEpsSeq n) (p / 2) (u x) :=
      superExactShiftPow_nonneg (ε := superEpsSeq n) (a := p / 2) (superEpsSeq_pos n)
    have hhalf_nonneg : 0 ≤ Hhalf x := Real.rpow_nonneg (abs_nonneg _) _
    have hdom_nonneg : 0 ≤ Hdom x := by
      dsimp [Hdom]
      positivity
    have hhalf_le_dom : Hhalf x ≤ Hdom x := by
      dsimp [Hdom]
      linarith
    have hshift_le :
        superExactShiftPow (superEpsSeq n) (p / 2) (u x) ≤ Hdom x := by
      simpa [Hdom, Hhalf] using
        superExactShiftPow_le_one_add_rpow_of_pos
          (ε := superEpsSeq n) (a := p / 2) (t := u x)
          (superEpsSeq_pos n) (superEpsSeq_le_one n) hp_half_nonneg hp_half_le_one hux
    have hshift_norm_le :
        ‖superExactShiftPow (superEpsSeq n) (p / 2) (u x)‖ ≤ ‖Hdom x‖ := by
      rw [Real.norm_of_nonneg hshift_nonneg, Real.norm_of_nonneg hdom_nonneg]
      exact hshift_le
    have hhalf_norm_le : ‖Hhalf x‖ ≤ ‖Hdom x‖ := by
      rw [Real.norm_of_nonneg hhalf_nonneg, Real.norm_of_nonneg hdom_nonneg]
      exact hhalf_le_dom
    have hfn_bound : ‖fn n x‖ ≤ ‖Hdom x‖ := by
      calc
        ‖fn n x‖
            = |η x| * ‖superExactShiftPow (superEpsSeq n) (p / 2) (u x)‖ := by
                simp [fn, superExactPowerCutoff_eq_mul_shiftPow, norm_mul]
        _ ≤ |η x| * ‖Hdom x‖ := by
            exact mul_le_mul_of_nonneg_left hshift_norm_le (abs_nonneg _)
        _ ≤ 1 * ‖Hdom x‖ := by
            exact mul_le_mul_of_nonneg_right (hη_bound x) (norm_nonneg _)
        _ = ‖Hdom x‖ := by ring
    have hf_bound : ‖f x‖ ≤ ‖Hdom x‖ := by
      calc
        ‖f x‖ = |η x| * ‖Hhalf x‖ := by
          simp [f, Hhalf, superPowerCutoffFwd, norm_mul]
        _ ≤ |η x| * ‖Hdom x‖ := by
            exact mul_le_mul_of_nonneg_left hhalf_norm_le (abs_nonneg _)
        _ ≤ 1 * ‖Hdom x‖ := by
            exact mul_le_mul_of_nonneg_right (hη_bound x) (norm_nonneg _)
        _ = ‖Hdom x‖ := by ring
    calc
      |fn n x - f x| ≤ ‖fn n x‖ + ‖f x‖ := by
        simpa [Real.norm_eq_abs] using norm_sub_le (fn n x) (f x)
      _ ≤ 2 * ‖Hdom x‖ := by
        linarith
      _ = 2 * Hdom x := by
        rw [Real.norm_of_nonneg hdom_nonneg]
  have hfn_tendsto :
      Filter.Tendsto (fun n => eLpNorm (fun x => fn n x - f x) 2 μ) Filter.atTop (nhds 0) := by
    exact super_tendsto_eLpNorm_zero_of_dominated htwo_Hdom_memLp hfn_meas hfn_dom <| by
      filter_upwards [hfn_tendsto_ae] with x hx
      have hconst : Filter.Tendsto (fun _ : ℕ => f x) Filter.atTop (nhds (f x)) :=
        tendsto_const_nhds
      simpa using hx.sub hconst
  let Bn : ℕ → Fin d → E → ℝ := fun n i x =>
    (fderiv ℝ η x) (EuclideanSpace.single i 1) *
      superExactShiftPow (superEpsSeq n) (p / 2) (u x)
  let B : Fin d → E → ℝ := fun i x =>
    (fderiv ℝ η x) (EuclideanSpace.single i 1) * Hhalf x
  have hCHhalf_memLp : MemLp (fun x => Cη * Hhalf x) 2 μ := by
    simpa [Hhalf, mul_assoc, mul_left_comm, mul_comm] using hHhalf_memLp.const_mul Cη
  have hCHdom_memLp : MemLp (fun x => Cη * Hdom x) 2 μ := by
    simpa [Hdom, Hhalf, mul_assoc, mul_left_comm, mul_comm] using hHdom_memLp.const_mul Cη
  have htwo_CHdom_memLp : MemLp (fun x => (2 * Cη) * Hdom x) 2 μ := by
    simpa [Hdom, Hhalf, mul_assoc, mul_left_comm, mul_comm] using
      hHdom_memLp.const_mul (2 * Cη)
  have hB_memLp :
      ∀ i : Fin d, MemLp (B i) 2 μ := by
    intro i
    refine hCHhalf_memLp.of_le ?_ ?_
    · have hcoord_meas :
        AEStronglyMeasurable
          (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) μ := by
        simpa using
          (((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
            continuous_const).aestronglyMeasurable)
      exact hcoord_meas.mul hHhalf_memLp.aestronglyMeasurable
    · filter_upwards with x
      have hcoord_le :
          |(fderiv ℝ η x) (EuclideanSpace.single i 1)| ≤ Cη := by
        exact le_trans
          (abs_fderiv_apply_le_norm_fderiv (d := d) (f := η) (x := x) i)
          (hη_grad_bound x)
      have hcoord_norm_le :
          ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ ≤ Cη := by
        simpa [Real.norm_eq_abs] using hcoord_le
      calc
        ‖B i x‖ = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖Hhalf x‖ := by
          simp [B, norm_mul]
        _ ≤ Cη * ‖Hhalf x‖ := by
          exact mul_le_mul hcoord_norm_le le_rfl (norm_nonneg _) hCη_nonneg
        _ = ‖Cη * Hhalf x‖ := by
          rw [norm_mul, Real.norm_of_nonneg hCη_nonneg]
  have hB_tendsto_ae :
      ∀ i : Fin d, ∀ᵐ x ∂μ, Filter.Tendsto (fun n => Bn n i x) Filter.atTop (nhds (B i x)) := by
    intro i
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hux : 0 < u x := hu_pos x (hΩ_sub hx)
    have hpow :=
      superExactShiftPow_tendsto_rpow_of_pos (a := p / 2) (t := u x) hux
    have hpow_eq :
        (u x) ^ (p / 2) = Hhalf x := by
      dsimp [Hhalf]
      rw [abs_of_pos hux]
    simpa [Bn, B, hpow_eq, Hhalf, mul_assoc, mul_left_comm, mul_comm] using
      Filter.Tendsto.const_mul ((fderiv ℝ η x) (EuclideanSpace.single i 1)) hpow
  have hBn_memLp :
      ∀ n i, MemLp (Bn n i) 2 μ := by
    intro n i
    refine hCHdom_memLp.of_le ?_ ?_
    · have hcoord_meas :
        AEStronglyMeasurable
          (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1)) μ := by
        simpa using
          (((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
            continuous_const).aestronglyMeasurable)
      have hshift_meas :
          AEStronglyMeasurable
            (fun x => superExactShiftPow (superEpsSeq n) (p / 2) (u x)) μ := by
        exact
          (superExactShiftPow_comp_aemeasurable
            (Ω := Ω) (u := u) (ε := superEpsSeq n) (a := p / 2)
            (superEpsSeq_pos n) hu).aestronglyMeasurable
      exact hcoord_meas.mul hshift_meas
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hux : 0 < u x := hu_pos x (hΩ_sub hx)
      have hshift_nonneg :
          0 ≤ superExactShiftPow (superEpsSeq n) (p / 2) (u x) :=
        superExactShiftPow_nonneg (ε := superEpsSeq n) (a := p / 2) (superEpsSeq_pos n)
      have hdom_nonneg : 0 ≤ Hdom x := by
        dsimp [Hdom]
        positivity
      have hshift_le :
          superExactShiftPow (superEpsSeq n) (p / 2) (u x) ≤ Hdom x := by
        simpa [Hdom, Hhalf] using
          superExactShiftPow_le_one_add_rpow_of_pos
            (ε := superEpsSeq n) (a := p / 2) (t := u x)
            (superEpsSeq_pos n) (superEpsSeq_le_one n) hp_half_nonneg hp_half_le_one hux
      have hshift_norm_le :
          ‖superExactShiftPow (superEpsSeq n) (p / 2) (u x)‖ ≤ ‖Hdom x‖ := by
        rw [Real.norm_of_nonneg hshift_nonneg, Real.norm_of_nonneg hdom_nonneg]
        exact hshift_le
      have hcoord_le :
          |(fderiv ℝ η x) (EuclideanSpace.single i 1)| ≤ Cη := by
        exact le_trans
          (abs_fderiv_apply_le_norm_fderiv (d := d) (f := η) (x := x) i)
          (hη_grad_bound x)
      have hcoord_norm_le :
          ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ ≤ Cη := by
        simpa [Real.norm_eq_abs] using hcoord_le
      calc
        ‖Bn n i x‖
            = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ *
                ‖superExactShiftPow (superEpsSeq n) (p / 2) (u x)‖ := by
                  simp [Bn, norm_mul]
        _ ≤ Cη * ‖Hdom x‖ := by
            exact
              (mul_le_mul hcoord_norm_le hshift_norm_le (norm_nonneg _) hCη_nonneg)
        _ = ‖Cη * Hdom x‖ := by
            rw [norm_mul, Real.norm_of_nonneg hCη_nonneg, Real.norm_of_nonneg hdom_nonneg]
  have hBn_fun_memLp :
      ∀ n i, MemLp (fun x => Bn n i x - B i x) 2 μ := by
    intro n i
    exact (hBn_memLp n i).sub (hB_memLp i)
  have hBn_tendsto :
      ∀ i : Fin d,
        Filter.Tendsto (fun n => eLpNorm (fun x => Bn n i x - B i x) 2 μ) Filter.atTop (nhds 0) := by
    intro i
    have hdom :
        ∀ n, ∀ᵐ x ∂μ, |Bn n i x - B i x| ≤ (2 * Cη) * Hdom x := by
      intro n
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hux : 0 < u x := hu_pos x (hΩ_sub hx)
      have hhalf_nonneg : 0 ≤ Hhalf x := Real.rpow_nonneg (abs_nonneg _) _
      have hdom_nonneg : 0 ≤ Hdom x := by
        dsimp [Hdom]
        positivity
      have hhalf_le_dom : Hhalf x ≤ Hdom x := by
        dsimp [Hdom]
        linarith
      have hcoord_le :
          |(fderiv ℝ η x) (EuclideanSpace.single i 1)| ≤ Cη := by
        exact le_trans
          (abs_fderiv_apply_le_norm_fderiv (d := d) (f := η) (x := x) i)
          (hη_grad_bound x)
      have hcoord_norm_le :
          ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ ≤ Cη := by
        simpa [Real.norm_eq_abs] using hcoord_le
      have hshift_nonneg :
          0 ≤ superExactShiftPow (superEpsSeq n) (p / 2) (u x) :=
        superExactShiftPow_nonneg (ε := superEpsSeq n) (a := p / 2) (superEpsSeq_pos n)
      have hshift_le :
          superExactShiftPow (superEpsSeq n) (p / 2) (u x) ≤ Hdom x := by
        simpa [Hdom, Hhalf] using
          superExactShiftPow_le_one_add_rpow_of_pos
            (ε := superEpsSeq n) (a := p / 2) (t := u x)
            (superEpsSeq_pos n) (superEpsSeq_le_one n) hp_half_nonneg hp_half_le_one hux
      have hshift_norm_le :
          ‖superExactShiftPow (superEpsSeq n) (p / 2) (u x)‖ ≤ ‖Hdom x‖ := by
        rw [Real.norm_of_nonneg hshift_nonneg, Real.norm_of_nonneg hdom_nonneg]
        exact hshift_le
      have hhalf_norm_le : ‖Hhalf x‖ ≤ ‖Hdom x‖ := by
        rw [Real.norm_of_nonneg hhalf_nonneg, Real.norm_of_nonneg hdom_nonneg]
        exact hhalf_le_dom
      have hBn_bound : ‖Bn n i x‖ ≤ Cη * ‖Hdom x‖ := by
        calc
          ‖Bn n i x‖
              = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ *
                  ‖superExactShiftPow (superEpsSeq n) (p / 2) (u x)‖ := by
                    simp [Bn, norm_mul]
          _ ≤ Cη * ‖Hdom x‖ := by
              exact mul_le_mul hcoord_norm_le hshift_norm_le (norm_nonneg _) hCη_nonneg
      have hB_bound : ‖B i x‖ ≤ Cη * ‖Hdom x‖ := by
        calc
          ‖B i x‖ = ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖Hhalf x‖ := by
            simp [B, norm_mul]
          _ ≤ ‖(fderiv ℝ η x) (EuclideanSpace.single i 1)‖ * ‖Hdom x‖ := by
              exact mul_le_mul_of_nonneg_left hhalf_norm_le (norm_nonneg _)
          _ ≤ Cη * ‖Hdom x‖ := by
              exact mul_le_mul hcoord_norm_le le_rfl (norm_nonneg _) hCη_nonneg
      calc
        |Bn n i x - B i x| ≤ ‖Bn n i x‖ + ‖B i x‖ := by
          simpa [Real.norm_eq_abs] using norm_sub_le (Bn n i x) (B i x)
        _ ≤ 2 * (Cη * ‖Hdom x‖) := by
          linarith
        _ = (2 * Cη) * Hdom x := by
          rw [Real.norm_of_nonneg hdom_nonneg]
          ring
    exact super_tendsto_eLpNorm_zero_of_dominated htwo_CHdom_memLp
      (fun n => (hBn_fun_memLp n i).aestronglyMeasurable) hdom <| by
        filter_upwards [hB_tendsto_ae i] with x hx
        have hconst : Filter.Tendsto (fun _ : ℕ => B i x) Filter.atTop (nhds (B i x)) :=
          tendsto_const_nhds
        simpa using hx.sub hconst
  let Gn : ℕ → Fin d → E → ℝ := fun n i x => (wfn n).weakGrad x i
  let AsingSeq : ℕ → Fin d → E → ℝ := fun n i x => Gn n i x - Bn n i x
  let Asing : Fin d → E → ℝ := fun i x =>
    η x * ((p / 2) * |u x| ^ (p / 2 - 1)) * hu.weakGrad x i
  have hAsingSeq_memLp :
      ∀ n i, MemLp (AsingSeq n i) 2 μ := by
    intro n i
    exact ((wfn n).weakGrad_component_memLp i).sub (hBn_memLp n i)
  have hAsingSeq_formula :
      ∀ n i x,
        AsingSeq n i x =
          η x * deriv (superExactShiftReg (superEpsSeq n) (p / 2)) (u x) *
            hu.weakGrad x i := by
    intro n i x
    dsimp [AsingSeq, Gn, Bn, wfn, wfnBig, hu]
    simp [MemW1pWitness.restrict]
    rw [superExactPowerCutoffWitness_grad
      (d := d) (u := u) (η := η) (ε := superEpsSeq n) (a := p / 2)
      (s := s) (Cη := Cη) (superEpsSeq_pos n) ha_pow hu1 hη hη_bound hη_grad_bound
      hη_sub_ball x i]
    ring
  have hAsing_tendsto_ae :
      ∀ i : Fin d, ∀ᵐ x ∂μ, Filter.Tendsto (fun n => AsingSeq n i x) Filter.atTop
        (nhds (Asing i x)) := by
    intro i
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hux : 0 < u x := hu_pos x (hΩ_sub hx)
    have hderiv := superExactFwd_deriv_tendsto (u := u) (p := p) (x := x) hux
    have hmul :
        Filter.Tendsto
          (fun n =>
            (η x * hu.weakGrad x i) *
              deriv (superExactShiftReg (superEpsSeq n) (p / 2)) (u x))
          Filter.atTop
          (nhds
            ((η x * hu.weakGrad x i) *
              ((p / 2) * |u x| ^ (p / 2 - 1)))) := by
      exact Filter.Tendsto.const_mul (η x * hu.weakGrad x i) hderiv
    have hEq :
        (fun n => AsingSeq n i x) =
          (fun n =>
            (η x * hu.weakGrad x i) *
              deriv (superExactShiftReg (superEpsSeq n) (p / 2)) (u x)) := by
      funext n
      rw [hAsingSeq_formula n i x]
      ring
    rw [hEq]
    simpa [Asing, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hAsing_aestrong :
      ∀ i : Fin d, AEStronglyMeasurable (Asing i) μ := by
    intro i
    exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun n => (hAsingSeq_memLp n i).aestronglyMeasurable) (hAsing_tendsto_ae i)
  let CE : ℝ := 2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1)
  have hCE_nonneg : 0 ≤ CE := by
    dsimp [CE]
    have hterm_nonneg : 0 ≤ A.1.Λ * (p / (1 - p)) ^ 2 + 1 := by
      exact add_nonneg (mul_nonneg A.1.Λ_nonneg (sq_nonneg _)) zero_le_one
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hterm_nonneg
  have hRhs_int :
      ∀ n, Integrable (fun x => superExactShiftPow (superEpsSeq n) p (u x)) μ := by
    intro n
    exact (superExactFwd_shiftPow_integrableOn_ball (u := u) (ε := superEpsSeq n) (p := p)
      (s := s) (superEpsSeq_pos n) hp hp1 hs (fun x hx => hu_pos x (hΩ_sub hx)) hu hpInt).integrable
  have hpIntΩ : Integrable (fun x => |u x| ^ p) μ := by
    exact hpInt.integrable
  have hJIntΩ : Integrable (fun x => 1 + |u x| ^ p) μ := by
    exact (one_add_rpow_integrableOn_ball (u := u) (p := p) (s := s) hs hpInt).integrable
  have hRhs_leJ :
      ∀ n,
        ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume ≤ J := by
    intro n
    have hpt :
        ∀ᵐ x ∂μ, superExactShiftPow (superEpsSeq n) p (u x) ≤ 1 + |u x| ^ p := by
      filter_upwards
        [superExactFwd_rhs_dom_on_ball (u := u) (p := p) (s := s) hp.le hp1.le hs
          (fun x hx => hu_pos x (hΩ_sub hx)) n] with x hx
      have hnonneg :
          0 ≤ superExactShiftPow (superEpsSeq n) p (u x) :=
        superExactShiftPow_nonneg (ε := superEpsSeq n) (a := p) (superEpsSeq_pos n)
      simpa [abs_of_nonneg hnonneg] using hx
    dsimp [J]
    exact integral_mono_ae (hRhs_int n) hJIntΩ hpt
  have hGn_energy :
      ∀ n,
        ∫ x in Ω, ‖(wfn n).weakGrad x‖ ^ 2 ∂volume ≤
          CE * ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume := by
    intro n
    exact superExactFwd_energy_mainBall
      (d := d) hd A (u := u) (η := η) (p := p) (s := s) (Cη := Cη)
      hp hp1 hs hs1 hu_pos hsuper hpInt hη hη_bound hη_grad_bound hη_sub_ball n
  have hGn_energyJ :
      ∀ n,
        ∫ x in Ω, ‖(wfn n).weakGrad x‖ ^ 2 ∂volume ≤ CE * J := by
    intro n
    calc
      ∫ x in Ω, ‖(wfn n).weakGrad x‖ ^ 2 ∂volume
          ≤ CE * ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume := hGn_energy n
      _ ≤ CE * J := by
          exact mul_le_mul_of_nonneg_left (hRhs_leJ n) hCE_nonneg
  have hBn_sq_bound :
      ∀ n i, ∫ x in Ω, (Bn n i x) ^ 2 ∂volume ≤ Cη ^ 2 * J := by
    intro n i
    have hBn_sq_int : Integrable (fun x => (Bn n i x) ^ 2) μ := by
      simpa [pow_two] using (hBn_memLp n i).integrable_sq
    have hBn_rhs_int :
        Integrable (fun x => Cη ^ 2 * superExactShiftPow (superEpsSeq n) p (u x)) μ := by
      exact (hRhs_int n).const_mul (Cη ^ 2)
    have hBn_pt :
        ∀ᵐ x ∂μ, (Bn n i x) ^ 2 ≤ Cη ^ 2 * superExactShiftPow (superEpsSeq n) p (u x) := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hux : 0 < u x := hu_pos x (hΩ_sub hx)
      have hcoord_sq_le :
          ((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2 ≤ Cη ^ 2 := by
        exact sq_le_sq.mpr (by
          simpa [abs_of_nonneg hCη_nonneg] using
            (le_trans
              (abs_fderiv_apply_le_norm_fderiv (d := d) (f := η) (x := x) i)
              (hη_grad_bound x)))
      have hpow_sq_eq :
          (superExactShiftPow (superEpsSeq n) (p / 2) (u x)) ^ 2 =
            superExactShiftPow (superEpsSeq n) p (u x) := by
        exact superExactFwd_power_sq_of_pos
          (u := u) (ε := superEpsSeq n) (p := p) (x := x) (superEpsSeq_pos n) hux
      have hpow_nonneg :
          0 ≤ superExactShiftPow (superEpsSeq n) p (u x) :=
        superExactShiftPow_nonneg (ε := superEpsSeq n) (a := p) (superEpsSeq_pos n)
      calc
        (Bn n i x) ^ 2
            = ((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2 *
                superExactShiftPow (superEpsSeq n) p (u x) := by
                  dsimp [Bn]
                  calc
                    ((fderiv ℝ η x) (EuclideanSpace.single i 1) *
                        superExactShiftPow (superEpsSeq n) (p / 2) (u x)) ^ 2
                        = ((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2 *
                            (superExactShiftPow (superEpsSeq n) (p / 2) (u x)) ^ 2 := by
                              ring
                    _ = ((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2 *
                          superExactShiftPow (superEpsSeq n) p (u x) := by
                            rw [hpow_sq_eq]
        _ ≤ Cη ^ 2 * superExactShiftPow (superEpsSeq n) p (u x) := by
            exact mul_le_mul_of_nonneg_right hcoord_sq_le hpow_nonneg
    have hmain :
        ∫ x in Ω, (Bn n i x) ^ 2 ∂volume ≤
          ∫ x in Ω, Cη ^ 2 * superExactShiftPow (superEpsSeq n) p (u x) ∂volume := by
      simpa [μ] using integral_mono_ae hBn_sq_int hBn_rhs_int hBn_pt
    calc
      ∫ x in Ω, (Bn n i x) ^ 2 ∂volume
          ≤ ∫ x in Ω, Cη ^ 2 * superExactShiftPow (superEpsSeq n) p (u x) ∂volume := hmain
      _ = Cη ^ 2 * ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume := by
            rw [integral_const_mul]
      _ ≤ Cη ^ 2 * J := by
            exact mul_le_mul_of_nonneg_left (hRhs_leJ n) (sq_nonneg _)
  have hAsingSeq_sq_bound :
      ∀ n i, ∫ x in Ω, (AsingSeq n i x) ^ 2 ∂volume ≤ 2 * (CE * J) + 2 * (Cη ^ 2 * J) := by
    intro n i
    have hpt :
        ∀ᵐ x ∂μ, (AsingSeq n i x) ^ 2 ≤ 2 * ‖(wfn n).weakGrad x‖ ^ 2 + 2 * (Bn n i x) ^ 2 := by
      filter_upwards with x
      have haux :
          (AsingSeq n i x) ^ 2 ≤ 2 * ((wfn n).weakGrad x i) ^ 2 + 2 * (Bn n i x) ^ 2 := by
        dsimp [AsingSeq, Gn]
        nlinarith [sq_nonneg ((wfn n).weakGrad x i + Bn n i x)]
      have hcoord_le :
          |(wfn n).weakGrad x i| ≤ ‖(wfn n).weakGrad x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((wfn n).weakGrad x) i
      have hcoord_sq_le :
          ((wfn n).weakGrad x i) ^ 2 ≤ ‖(wfn n).weakGrad x‖ ^ 2 := by
        exact sq_le_sq.mpr (by
          have hnorm_nonneg : 0 ≤ ‖(wfn n).weakGrad x‖ := norm_nonneg _
          simpa [Real.norm_eq_abs, abs_of_nonneg hnorm_nonneg] using hcoord_le)
      calc
        (AsingSeq n i x) ^ 2 ≤ 2 * ((wfn n).weakGrad x i) ^ 2 + 2 * (Bn n i x) ^ 2 := haux
        _ ≤ 2 * ‖(wfn n).weakGrad x‖ ^ 2 + 2 * (Bn n i x) ^ 2 := by
            have htwice :
                2 * ((wfn n).weakGrad x i) ^ 2 ≤ 2 * ‖(wfn n).weakGrad x‖ ^ 2 := by
              exact mul_le_mul_of_nonneg_left hcoord_sq_le (by positivity)
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_right htwice (2 * (Bn n i x) ^ 2)
    have hintL : Integrable (fun x => (AsingSeq n i x) ^ 2) μ := by
      simpa [pow_two] using (hAsingSeq_memLp n i).integrable_sq
    have hintR :
        Integrable (fun x => 2 * ‖(wfn n).weakGrad x‖ ^ 2 + 2 * (Bn n i x) ^ 2) μ := by
      exact ((wfn n).weakGrad_norm_memLp.integrable_sq.const_mul (2 : ℝ)).add
        ((hBn_memLp n i).integrable_sq.const_mul (2 : ℝ))
    calc
      ∫ x in Ω, (AsingSeq n i x) ^ 2 ∂volume
          = ∫ x, (AsingSeq n i x) ^ 2 ∂μ := by simp [μ]
      _ ≤ ∫ x, (2 * ‖(wfn n).weakGrad x‖ ^ 2 + 2 * (Bn n i x) ^ 2) ∂μ := by
            exact integral_mono_ae hintL hintR hpt
      _ = 2 * ∫ x in Ω, ‖(wfn n).weakGrad x‖ ^ 2 ∂volume +
            2 * ∫ x in Ω, (Bn n i x) ^ 2 ∂volume := by
            simp [μ, integral_add,
              ((wfn n).weakGrad_norm_memLp.integrable_sq.const_mul (2 : ℝ)),
              ((hBn_memLp n i).integrable_sq.const_mul (2 : ℝ)), integral_const_mul]
      _ ≤ 2 * (CE * J) + 2 * (Cη ^ 2 * J) := by
            gcongr
            · exact hGn_energyJ n
            · exact hBn_sq_bound n i
  have hAsing_memLp :
      ∀ i : Fin d, MemLp (Asing i) 2 μ := by
    intro i
    have hFatou :
        ∫⁻ x, ENNReal.ofReal ((Asing i x) ^ 2) ∂μ ≤
          Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal ((AsingSeq n i x) ^ 2) ∂μ) Filter.atTop := by
      have hmeas :
          ∀ n, AEMeasurable (fun x => ENNReal.ofReal ((AsingSeq n i x) ^ 2)) μ := by
        intro n
        exact (((hAsingSeq_memLp n i).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal)
      have hleft :
          ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal ((AsingSeq n i x) ^ 2)) Filter.atTop ∂μ ≤
            Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal ((AsingSeq n i x) ^ 2) ∂μ) Filter.atTop :=
        MeasureTheory.lintegral_liminf_le' (μ := μ) hmeas
      have hlim :
          (fun x =>
            Filter.liminf (fun n => ENNReal.ofReal ((AsingSeq n i x) ^ 2)) Filter.atTop) =ᵐ[μ]
            (fun x => ENNReal.ofReal ((Asing i x) ^ 2)) := by
        filter_upwards [hAsing_tendsto_ae i] with x hx
        have hsq :
            Filter.Tendsto (fun n => ENNReal.ofReal ((AsingSeq n i x) ^ 2)) Filter.atTop
              (nhds (ENNReal.ofReal ((Asing i x) ^ 2))) := by
          exact (ENNReal.continuous_ofReal.tendsto _
            |>.comp (((continuous_pow 2).tendsto (Asing i x)).comp hx))
        simp [hsq.liminf_eq]
      calc
        ∫⁻ x, ENNReal.ofReal ((Asing i x) ^ 2) ∂μ
            = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal ((AsingSeq n i x) ^ 2)) Filter.atTop ∂μ := by
                exact lintegral_congr_ae hlim.symm
        _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal ((AsingSeq n i x) ^ 2) ∂μ) Filter.atTop := hleft
    have hBound_ne_top :
        Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal ((AsingSeq n i x) ^ 2) ∂μ) Filter.atTop ≠ ⊤ := by
      apply ne_of_lt
      have htop : ENNReal.ofReal (2 * (CE * J) + 2 * (Cη ^ 2 * J)) < ⊤ := by simp
      have hle :
          Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal ((AsingSeq n i x) ^ 2) ∂μ) Filter.atTop ≤
            ENNReal.ofReal (2 * (CE * J) + 2 * (Cη ^ 2 * J)) := by
        refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => ?_)
        have hEq :
            ∫⁻ x, ENNReal.ofReal ((AsingSeq n i x) ^ 2) ∂μ =
              ENNReal.ofReal (∫ x in Ω, (AsingSeq n i x) ^ 2 ∂volume) := by
          change
            ∫⁻ x, ENNReal.ofReal ((AsingSeq n i x) ^ 2) ∂μ =
              ENNReal.ofReal (∫ x, (AsingSeq n i x) ^ 2 ∂μ)
          exact
            (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              (μ := μ) (f := fun x => (AsingSeq n i x) ^ 2)
              ((hAsingSeq_memLp n i).integrable_sq)
              (ae_of_all _ fun _ => sq_nonneg _)).symm
        rw [hEq]
        exact ENNReal.ofReal_le_ofReal (hAsingSeq_sq_bound n i)
      exact lt_of_le_of_lt hle htop
    have hAsing_sq_int :
        Integrable (fun x => (Asing i x) ^ 2) μ := by
      have hlin_top :
          ∫⁻ x, ENNReal.ofReal ((Asing i x) ^ 2) ∂μ ≠ ⊤ := by
        exact ne_of_lt (lt_of_le_of_lt hFatou (lt_top_iff_ne_top.mpr hBound_ne_top))
      have hInt :=
        integrable_toReal_of_lintegral_ne_top
          (((hAsing_aestrong i).aemeasurable.pow_const 2).ennreal_ofReal) hlin_top
      simpa [ENNReal.toReal_ofReal, sq_nonneg] using hInt
    exact (MeasureTheory.memLp_two_iff_integrable_sq (hAsing_aestrong i)).2 hAsing_sq_int
  have hAsing_fun_memLp :
      ∀ n i, MemLp (fun x => AsingSeq n i x - Asing i x) 2 μ := by
    intro n i
    exact (hAsingSeq_memLp n i).sub (hAsing_memLp i)
  have hAsing_tendsto :
      ∀ i : Fin d,
        Filter.Tendsto (fun n => eLpNorm (fun x => AsingSeq n i x - Asing i x) 2 μ)
          Filter.atTop (nhds 0) := by
    intro i
    have htwo_Asing_memLp : MemLp (fun x => 2 * |Asing i x|) 2 μ := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using ((hAsing_memLp i).norm.const_mul (2 : ℝ))
    have hdom :
        ∀ n, ∀ᵐ x ∂μ, |AsingSeq n i x - Asing i x| ≤ 2 * |Asing i x| := by
      intro n
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hux : 0 < u x := hu_pos x (hΩ_sub hx)
      have hlimit_nonneg : 0 ≤ (p / 2) * |u x| ^ (p / 2 - 1) := by
        exact mul_nonneg hp_half_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      have hseq_abs_le : |AsingSeq n i x| ≤ |Asing i x| := by
        have hderiv_nonneg :
            0 ≤ deriv (superExactShiftReg (superEpsSeq n) (p / 2)) (u x) := by
          rw [superExactShiftReg_deriv_eq_shifted (ε := superEpsSeq n) (a := p / 2)
            (superEpsSeq_pos n) hux]
          have hsum_nonneg : 0 ≤ superEpsSeq n + u x := by
            linarith [superEpsSeq_pos n, hux]
          exact mul_nonneg hp_half_nonneg
            (Real.rpow_nonneg hsum_nonneg _)
        have hderiv_le :=
          superExactShiftReg_deriv_le_rpow_of_pos
            (ε := superEpsSeq n) (a := p / 2) (t := u x)
            (superEpsSeq_pos n) hp_half_nonneg hp_half_le_one hux
        calc
          |AsingSeq n i x|
              = |η x| *
                  deriv (superExactShiftReg (superEpsSeq n) (p / 2)) (u x) *
                  |hu.weakGrad x i| := by
                    rw [hAsingSeq_formula n i x]
                    rw [abs_mul, abs_mul, abs_of_nonneg hderiv_nonneg]
          _ ≤ |η x| * ((p / 2) * |u x| ^ (p / 2 - 1)) * |hu.weakGrad x i| := by
              gcongr
          _ = |Asing i x| := by
              symm
              dsimp [Asing]
              rw [abs_mul, abs_mul, abs_of_nonneg hlimit_nonneg]
      calc
        |AsingSeq n i x - Asing i x| ≤ |AsingSeq n i x| + |Asing i x| := by
          simpa [Real.norm_eq_abs] using norm_sub_le (AsingSeq n i x) (Asing i x)
        _ ≤ 2 * |Asing i x| := by linarith
    exact super_tendsto_eLpNorm_zero_of_dominated htwo_Asing_memLp
      (fun n => (hAsing_fun_memLp n i).aestronglyMeasurable) hdom <| by
        filter_upwards [hAsing_tendsto_ae i] with x hx
        have hconst : Filter.Tendsto (fun _ : ℕ => Asing i x) Filter.atTop (nhds (Asing i x)) :=
          tendsto_const_nhds
        simpa using hx.sub hconst
  let gComp : Fin d → E → ℝ := fun i x => Asing i x + B i x
  have hGn_fun_memLp :
      ∀ n i, MemLp (fun x => Gn n i x - gComp i x) 2 μ := by
    intro n i
    have hEq :
        (fun x => Gn n i x - gComp i x) =
          (fun x => (AsingSeq n i x - Asing i x) + (Bn n i x - B i x)) := by
      ext x
      dsimp [Gn, gComp, AsingSeq]
      ring
    rw [hEq]
    exact (hAsing_fun_memLp n i).add (hBn_fun_memLp n i)
  have hGn_tendsto :
      ∀ i : Fin d,
        Filter.Tendsto (fun n => eLpNorm (fun x => Gn n i x - gComp i x) 2 μ)
          Filter.atTop (nhds 0) := by
    intro i
    let rhs : ℕ → ENNReal := fun n =>
      eLpNorm (fun x => AsingSeq n i x - Asing i x) 2 μ +
        eLpNorm (fun x => Bn n i x - B i x) 2 μ
    have hbound :
        ∀ n,
          eLpNorm (fun x => Gn n i x - gComp i x) 2 μ ≤ rhs n := by
      intro n
      have hEq :
          (fun x => Gn n i x - gComp i x) =
            (fun x => (AsingSeq n i x - Asing i x) + (Bn n i x - B i x)) := by
        ext x
        dsimp [Gn, gComp, AsingSeq]
        ring
      rw [hEq]
      exact eLpNorm_add_le
        (hAsing_fun_memLp n i).aestronglyMeasurable
        (hBn_fun_memLp n i).aestronglyMeasurable (by norm_num)
    have hsum_tendsto :
        Filter.Tendsto rhs Filter.atTop (nhds 0) := by
      simpa [rhs] using (hAsing_tendsto i).add (hBn_tendsto i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
      (fun _ => bot_le) hbound
  have hWeakComp :
      ∀ i : Fin d, HasWeakPartialDeriv i (gComp i) f Ω := by
    intro i
    have hf_memLp' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using hf_memLp
    have hgComp_memLp' : MemLp (gComp i) (ENNReal.ofReal (2 : ℝ)) μ := by
      have hEq :
          gComp i = fun x => Asing i x + B i x := by
        funext x
        simp [gComp]
      rw [hEq, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
      exact (hAsing_memLp i).add (hB_memLp i)
    have hGn_isWeak : ∀ n, HasWeakPartialDeriv i (Gn n i) (fn n) Ω := by
      intro n
      simpa [Gn] using (wfn n).isWeakGrad i
    have hfn_fun_memLp' :
        ∀ n, MemLp (fun x => fn n x - f x) (ENNReal.ofReal (2 : ℝ)) μ := by
      intro n
      simpa using hfn_fun_memLp n
    have hfn_tendsto' :
        Filter.Tendsto
          (fun n => eLpNorm (fun x => fn n x - f x) (ENNReal.ofReal (2 : ℝ)) μ)
          Filter.atTop (nhds 0) := by
      simpa using hfn_tendsto
    have hGn_fun_memLp' :
        ∀ n, MemLp (fun x => Gn n i x - gComp i x) (ENNReal.ofReal (2 : ℝ)) μ := by
      intro n
      simpa using hGn_fun_memLp n i
    have hGn_tendsto' :
        Filter.Tendsto
          (fun n => eLpNorm (fun x => Gn n i x - gComp i x) (ENNReal.ofReal (2 : ℝ)) μ)
          Filter.atTop (nhds 0) := by
      simpa using hGn_tendsto i
    refine HasWeakPartialDeriv.of_eLpNormApprox_p
      (d := d) (Ω := Ω) (p := 2) (hΩ := Metric.isOpen_ball) (hp := by norm_num)
      (i := i) (f := f) (g := gComp i) (ψ := fn) (gψ := fun n => Gn n i)
      hf_memLp' hgComp_memLp' hGn_isWeak
      hfn_fun_memLp' hfn_tendsto' hGn_fun_memLp' hGn_tendsto'
  let G : E → E := fun x => WithLp.toLp 2 fun i => gComp i x
  let hwv : MemW1pWitness 2 f Ω := {
    memLp := hf_memLp
    weakGrad := G
    weakGrad_component_memLp := by
      intro i
      have hEq : (fun x => G x i) = gComp i := by
        funext x
        simp [G]
      rw [hEq]
      have hgComp_memLp :
          MemLp (gComp i) 2 μ := by
        have hEq' :
            gComp i = fun x => Asing i x + B i x := by
          funext x
          simp [gComp]
        rw [hEq']
        exact (hAsing_memLp i).add (hB_memLp i)
      simpa using hgComp_memLp
    isWeakGrad := by
      intro i
      have hEq : (fun x => G x i) = gComp i := by
        funext x
        simp [G]
      rw [hEq]
      exact hWeakComp i }
  have hGn_comp_tendsto_ae :
      ∀ i : Fin d, ∀ᵐ x ∂μ, Filter.Tendsto (fun n => Gn n i x) Filter.atTop
        (nhds (gComp i x)) := by
    intro i
    filter_upwards [hAsing_tendsto_ae i, hB_tendsto_ae i] with x hA hB
    have hEq :
        (fun n => Gn n i x) = (fun n => AsingSeq n i x + Bn n i x) := by
      funext n
      dsimp [AsingSeq, Gn]
      ring
    rw [hEq]
    have hsum :
        Filter.Tendsto (fun n => AsingSeq n i x + Bn n i x) Filter.atTop
          (nhds (Asing i x + B i x)) := hA.add hB
    simpa [gComp] using hsum
  have hGn_vec_tendsto_ae :
      ∀ᵐ x ∂μ, Filter.Tendsto (fun n => (wfn n).weakGrad x) Filter.atTop
        (nhds (hwv.weakGrad x)) := by
    have hcoords :
        ∀ᵐ x ∂μ, ∀ i : Fin d, Filter.Tendsto (fun n => Gn n i x) Filter.atTop
          (nhds (gComp i x)) := by
      rw [ae_all_iff]
      intro i
      exact hGn_comp_tendsto_ae i
    filter_upwards [hcoords] with x hx
    have hpi :
        Filter.Tendsto (fun n : ℕ => fun i : Fin d => Gn n i x) Filter.atTop
          (nhds fun i : Fin d => gComp i x) := by
      rw [tendsto_pi_nhds]
      intro i
      exact hx i
    have htoLp :
        Filter.Tendsto (fun y : Fin d → ℝ => WithLp.toLp 2 y) (nhds fun i : Fin d => gComp i x)
          (nhds (WithLp.toLp 2 fun i : Fin d => gComp i x)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto (fun i : Fin d => gComp i x)
    simpa [G, hwv, Gn, Function.comp_def] using htoLp.comp hpi
  have hFatou :
      ∫⁻ x, ENNReal.ofReal (‖hwv.weakGrad x‖ ^ 2) ∂μ ≤
        Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2) ∂μ) Filter.atTop := by
    have hmeas :
        ∀ n, AEMeasurable (fun x => ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2)) μ := by
      intro n
      have hsq_meas :
          AEMeasurable (fun x => ‖(wfn n).weakGrad x‖ ^ 2) μ := by
        exact (wfn n).weakGrad_norm_memLp.aestronglyMeasurable.aemeasurable.pow_const 2
      exact hsq_meas.ennreal_ofReal
    have hleft :
        ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2)) Filter.atTop ∂μ ≤
          Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2) ∂μ) Filter.atTop :=
      MeasureTheory.lintegral_liminf_le' (μ := μ) hmeas
    have hlim :
        (fun x =>
          Filter.liminf (fun n => ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2)) Filter.atTop) =ᵐ[μ]
            (fun x => ENNReal.ofReal (‖hwv.weakGrad x‖ ^ 2)) := by
      filter_upwards [hGn_vec_tendsto_ae] with x hx
      have hsq :
          Filter.Tendsto (fun n => ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2)) Filter.atTop
            (nhds (ENNReal.ofReal (‖hwv.weakGrad x‖ ^ 2))) := by
        exact ((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).tendsto _).comp hx
      exact hsq.liminf_eq
    calc
      ∫⁻ x, ENNReal.ofReal (‖hwv.weakGrad x‖ ^ 2) ∂μ
          = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2)) Filter.atTop ∂μ := by
              exact lintegral_congr_ae hlim.symm
      _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2) ∂μ) Filter.atTop := hleft
  have hRhs_meas :
      ∀ n, AEStronglyMeasurable (fun x => superExactShiftPow (superEpsSeq n) p (u x)) μ := by
    intro n
    exact
      (superExactShiftPow_comp_aemeasurable
        (Ω := Ω) (u := u) (ε := superEpsSeq n) (a := p) (superEpsSeq_pos n)
        hu).aestronglyMeasurable
  have hRhs_dom :
      ∀ n, ∀ᵐ x ∂μ, |superExactShiftPow (superEpsSeq n) p (u x)| ≤ 1 + |u x| ^ p := by
    intro n
    exact
      superExactFwd_rhs_dom_on_ball (u := u) (p := p) (s := s)
        hp.le hp1.le hs (fun x hx => hu_pos x (hΩ_sub hx)) n
  have hRhs_tendsto :
      Filter.Tendsto
        (fun n => ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume)
        Filter.atTop (nhds I) := by
    have hpt :
        ∀ᵐ x ∂μ, Filter.Tendsto (fun n => superExactShiftPow (superEpsSeq n) p (u x))
          Filter.atTop
          (nhds (|u x| ^ p)) := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact superExactFwd_rhs_tendsto (u := u) (p := p) (x := x) (hu_pos x (hΩ_sub hx))
    have hmain :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun x => 1 + |u x| ^ p) hRhs_meas hJIntΩ hRhs_dom hpt
    simpa [μ, I] using hmain
  have hleft_eq :
      ∫⁻ x, ENNReal.ofReal (‖hwv.weakGrad x‖ ^ 2) ∂μ =
        ENNReal.ofReal (∫ x in Ω, ‖hwv.weakGrad x‖ ^ 2 ∂volume) := by
    change
      ∫⁻ x, ENNReal.ofReal (‖hwv.weakGrad x‖ ^ 2) ∂μ =
        ENNReal.ofReal (∫ x, ‖hwv.weakGrad x‖ ^ 2 ∂μ)
    exact
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := μ) (f := fun x => ‖hwv.weakGrad x‖ ^ 2)
        hwv.weakGrad_norm_memLp.integrable_sq
        (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hright_eq :
      ∀ n,
        ∫⁻ x, ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2) ∂μ =
          ENNReal.ofReal (∫ x in Ω, ‖(wfn n).weakGrad x‖ ^ 2 ∂volume) := by
    intro n
    change
      ∫⁻ x, ENNReal.ofReal (‖(wfn n).weakGrad x‖ ^ 2) ∂μ =
        ENNReal.ofReal (∫ x, ‖(wfn n).weakGrad x‖ ^ 2 ∂μ)
    exact
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := μ) (f := fun x => ‖(wfn n).weakGrad x‖ ^ 2)
        (wfn n).weakGrad_norm_memLp.integrable_sq
        (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hmain_enn :
      ENNReal.ofReal (∫ x in Ω, ‖hwv.weakGrad x‖ ^ 2 ∂volume) ≤ ENNReal.ofReal (CE * I) := by
    rw [← hleft_eq]
    refine le_trans hFatou ?_
    rw [Filter.liminf_congr (Filter.Eventually.of_forall hright_eq)]
    have hliminf_le :
        Filter.liminf (fun n => ENNReal.ofReal (∫ x in Ω, ‖(wfn n).weakGrad x‖ ^ 2 ∂volume))
          Filter.atTop ≤
        Filter.liminf
          (fun n => ENNReal.ofReal
            (CE * ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume))
          Filter.atTop := by
      refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
      · exact Filter.Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hGn_energy n)
    have hmul_tendsto :
        Filter.Tendsto
          (fun n => CE * ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume)
          Filter.atTop (nhds (CE * I)) := by
      exact Filter.Tendsto.const_mul CE hRhs_tendsto
    have hRhs_enn_tendsto :
        Filter.Tendsto
          (fun n => ENNReal.ofReal
            (CE * ∫ x in Ω, superExactShiftPow (superEpsSeq n) p (u x) ∂volume))
          Filter.atTop (nhds (ENNReal.ofReal (CE * I))) := by
      exact (ENNReal.continuous_ofReal.tendsto _).comp hmul_tendsto
    exact hliminf_le.trans_eq hRhs_enn_tendsto.liminf_eq
  have hmain_real :
      ∫ x in Ω, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤ CE * I := by
    exact (ENNReal.ofReal_le_ofReal_iff (by exact mul_nonneg hCE_nonneg hI_nonneg)).mp hmain_enn
  refine ⟨hwv, ?_⟩
  simpa [CE, I] using hmain_real
end DeGiorgi
