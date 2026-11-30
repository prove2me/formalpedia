-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.tof_torus_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:25:48.281489+00:00
-- url     : https://prove2.me/submissions/d790574a-74e4-443c-8d7f-ba670baa3651

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Theorems.hex_2a.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_torLift_mk
import Theorems.hex_a3.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_coeff_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12
private theorem hasSum_norm_sq_mFourierCoeff_eq_integral_norm_sq {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ)) :
    HasSum (fun n : Fin d → ℤ => ‖mFourierCoeff f n‖ ^ 2) (∫ t, ‖f t‖ ^ 2) := by
  have hae : (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f :
      UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f := by
    first
    | exact ContinuousMap.coeFn_toLp f
    | exact ContinuousMap.coeFn_toLp (μ := volume) f
    | exact ContinuousMap.coeFn_toLp ℂ f
    | exact ContinuousMap.coeFn_toLp _ _ _ f
  have h := hasSum_sq_mFourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f)
  have e1 : ∀ n, mFourierCoeff
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f) n =
        mFourierCoeff f n := by
    intro n
    first
    | exact mFourierCoeff_toLp f n
    | exact mFourierCoeff_toLp n
    | exact mFourierCoeff_toLp (f := f) n
    | simp [mFourierCoeff_toLp]
  have e2 : ∫ t, ‖(ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f) t‖ ^ 2
      = ∫ t, ‖f t‖ ^ 2 :=
    integral_congr_ae (hae.mono fun t ht => by simp only [ht])
  simp only [e1] at h
  rw [e2] at h
  exact h
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {d : ℕ} (F : (Fin d → ℝ) → ℂ) (hF : Continuous F)
    (hper : ∀ (x : Fin d → ℝ) (n : Fin d → ℤ), F (x + fun i => (n i : ℝ)) = F x)
    (hcoef : ∀ n : Fin d → ℤ, ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      cexp (-(2 * Real.pi * I * ∑ i, (n i : ℂ) * x i)) * F x = 0) (x : Fin d → ℝ) :
    F x = 0 := by
  obtain ⟨f, hfx⟩ : ∃ f : C(UnitAddTorus (Fin d), ℂ), ∀ y, f (tof_torMk d y) = F y :=
    ⟨tof_torLift F hF hper, tof_torLift_mk F hF hper⟩
  have hc : ∀ n, mFourierCoeff f n = 0 := fun n => (tof_coeff_eq f F hfx n).trans (hcoef n)
  have hp := hasSum_norm_sq_mFourierCoeff_eq_integral_norm_sq f
  have h0 : HasSum (fun n : Fin d → ℤ => ‖mFourierCoeff f n‖ ^ 2) 0 := by
    have e : (fun n : Fin d → ℤ => ‖mFourierCoeff f n‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext n
      rw [hc n]
      simp
    rw [e]
    exact hasSum_zero
  have hI : ∫ t, ‖f t‖ ^ 2 = 0 := hp.unique h0
  have hcont : Continuous (fun t => ‖f t‖ ^ 2) := f.continuous.norm.pow 2
  have hint : Integrable (fun t => ‖f t‖ ^ 2) (volume : Measure (UnitAddTorus (Fin d))) := by
    first
    | exact integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
    | exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    | exact (ContinuousMap.mk _ hcont).integrable
  have hae := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖f t‖) hint).mp hI
  have heq : (fun t => ‖f t‖ ^ 2) = (0 : UnitAddTorus (Fin d) → ℝ) := by
    first
    | exact (Continuous.ae_eq_iff_eq volume hcont continuous_zero).mp hae
    | exact (Continuous.ae_eq_iff_eq hcont continuous_zero).mp hae
  have h1 : ‖f (tof_torMk d x)‖ ^ 2 = 0 := congrFun heq (tof_torMk d x)
  rw [hfx] at h1
  simpa using h1
end ReciprocityTheory.ChartRestriction.G.I2
