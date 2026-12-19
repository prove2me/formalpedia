-- Prove2me | solution 1 for CVQKD.Discrete.geometric_parseval
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:33:28.800975+00:00
-- url     : https://prove2.me/submissions/7704d838-557d-4cd7-9661-c0373ac97c98

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_18.hex_18.Def_CVQKD_Discrete_Covariance_Tilt
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Theorems.hex_58.hex_bb.Thm_CVQKD_Components_displacedThermalOperator_eigen
import Theorems.hex_78.hex_1f.Thm_CVQKD_Discrete_integrable_scalar_score
import Theorems.hex_df.hex_15.Thm_CVQKD_Discrete_scoreEffect_diagonal
import Theorems.hex_9a.hex_ce.Thm_CVQKD_Discrete_tilt_thermal_kernel
import Theorems.hex_d6.hex_aa.Thm_CVQKD_Discrete_unitary_eigen_sum

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

private theorem thermal_tilt {r : ℝ} (h : 0 < r) (h1 : r < 1) (m : ℂ) :
    (1-r : ℂ) • geometricTilt r m =
      (r:ℂ) • operator (displacedThermalOperator r m) := by
  apply operator_eq_of_opticalKernel_eq
  intro α β
  have he : (1-r : ℂ) • geometricTilt r m (oneModeCoherent (β 0)) =
      (r:ℂ) • operator (displacedThermalOperator r m) (oneModeCoherent (β 0)) :=
    bargmann_ext (fun z => tilt_thermal_kernel h h1 m z (β 0))
  rw [oneModeCoherent,oneModeAmplitude_eq] at he
  rw [smul_apply,smul_apply,he]

private theorem geometricTilt_basis {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) (k : ℕ) :
    geometricTilt r m (displacement m (oneModeBasis k)) =
      (↑(r * r^k) : ℂ) • displacement m (oneModeBasis k) := by
  rcases h1.eq_or_lt with rfl|hs
  · simp [geometricTilt,tiltEffect,tiltCenter,tiltOffset]
  have hc : (1-r : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
  apply smul_right_injective _ hc
  have he := DFunLike.congr_fun (thermal_tilt h hs m) (displacement m (oneModeBasis k))
  rw [smul_apply,smul_apply,displacedThermalOperator_eigen h.le hs,smul_smul] at he
  dsimp only
  rw [he,smul_smul,thermalWeight]
  push_cast
  ring_nf

private theorem geometricTilt_sum {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) (u : Mode) :
    HasSum (fun k : ℕ => r * r^k * ‖inner ℂ (displacement m (oneModeBasis k)) u‖^2)
      (inner ℂ u (geometricTilt r m u)).re :=
  unitary_eigen_sum oneModeBasis (displacement m) (geometricTilt r m) (fun k => r*r^k)
    (geometricTilt_basis h h1 m) u
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem solution {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) (u : Mode) :
    (∑' j : ℕ, ENNReal.ofReal (r * r^j * ‖inner ℂ (displacement m (oneModeBasis j)) u‖^2)) =
      ∫⁻ z : ℂ, ENNReal.ofReal (testWindow r m z * ‖inner ℂ (oneModeCoherent z) u‖^2) := by
  have hs : 0 ≤ r⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ h).mpr h1)
  have he : geometricTilt r m = scoreEffect (r⁻¹-1) 1 1 m := by
    simp [geometricTilt,scoreEffect,scoreShift,tiltCenter,tiltOffset]
  have ht := geometricTilt_sum h h1 m u
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ht.summable,ht.tsum_eq,
    he,scoreEffect_diagonal hs zero_lt_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_scalar_score hs zero_lt_one 1 m u)
      (Eventually.of_forall (fun _ => by dsimp; positivity))]
  rfl
