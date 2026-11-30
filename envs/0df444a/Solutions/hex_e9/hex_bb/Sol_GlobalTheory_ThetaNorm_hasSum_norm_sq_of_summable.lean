-- Prove2me | solution 1 for GlobalTheory.ThetaNorm.hasSum_norm_sq_of_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:21.397131+00:00
-- url     : https://prove2.me/submissions/7de6e59d-4c65-4f4c-a268-16d887ad8fd8

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_87.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UnfoldZn
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Theorems.hex_84.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_torus_parseval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaNorm
namespace GlobalTheory.ThetaNorm
theorem _root_.solution {g : ℕ} {c : (Fin g → ℤ) → ℂ} (hc : Summable fun m => ‖c m‖) :
    HasSum (fun m => ‖c m‖ ^ 2) (∫ x in Set.Icc (0 : Fin g → ℝ) 1,
      ‖∑' m, c m * cexp (2 * π * I * ((fun i => (m i : ℂ)) ⬝ᵥ fun i => (x i : ℂ)))‖ ^ 2) := by
  have hn (m : Fin g → ℤ) (x : Fin g → ℝ) :
      ‖c m * cexp (2 * π * I * ((fun i => (m i : ℂ)) ⬝ᵥ fun i => (x i : ℂ)))‖ = ‖c m‖ := by
    rw [norm_mul, Complex.norm_exp]
    simp [dotProduct]
  have hbox : {x : Fin g → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =ᵐ[volume] Set.Icc 0 1 := by
    have e : {x : Fin g → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
        Set.univ.pi fun i => Set.Ioc ((0 : Fin g → ℝ) i) ((1 : Fin g → ℝ) i) := by
      ext; simp
    rw [e]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  have h := ReciprocityTheory.ChartRestriction.G.I2.tof_torus_parseval
    (fun x : Fin g → ℝ =>
      ∑' m, c m * cexp (2 * π * I * ((fun i => (m i : ℂ)) ⬝ᵥ fun i => (x i : ℂ))))
    (continuous_tsum (fun m => by simp only [dotProduct]; fun_prop) hc fun m x => (hn m x).le)
    (fun x n => tsum_congr fun m => by
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m ⬝ᵥ n, ?_⟩
      simp only [dotProduct, Pi.add_apply]
      push_cast
      simp only [mul_add, Finset.sum_add_distrib]
      ring)
  simp only [setIntegral_congr_set hbox] at h
  convert h using 3 with n
  rw [← integral_Icc_tsum_mul_cexp hc n]
  congr 2
  funext x
  rw [mul_comm, neg_mul]
  rfl
end GlobalTheory.ThetaNorm
