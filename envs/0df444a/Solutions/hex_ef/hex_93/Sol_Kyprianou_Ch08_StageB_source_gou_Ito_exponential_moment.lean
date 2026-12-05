-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_Ito_exponential_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:29:19.884186+00:00
-- url     : https://prove2.me/submissions/c3987642-966a-46e7-ba3b-f9684fb4fc2d

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Theorems.hex_df.hex_ec.Thm_Kyprianou_Ch08_StageB_sourceRestrictedFutureProductV1
import Theorems.hex_23.hex_40.Thm_Kyprianou_Ch08_StageB_source_result81_law_laplace_convex
import Theorems.hex_8e.hex_72.Thm_Kyprianou_Ch08_StageB_source_gou_log_jumps_give_local_psi_quotient
import Theorems.hex_ef.hex_58.Thm_Kyprianou_Ch08_StageB_source_gou_exponential_ito_mesh_mgf
import Theorems.hex_00.hex_c7.Thm_Kyprianou_Ch08_StageB_exponential_moment_limit_from_doubled_moments
import Theorems.hex_3d.hex_d9.Thm_Kyprianou_Ch08_StageB_continuous_left_mesh_integral
import Theorems.hex_b0.hex_7e.Thm_Kyprianou_Ch08_StageB_ou_exponential_primitive_substitution

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (M : GOUInput Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P M.driver) ψ)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure)
    (t : ℝ≥0) (v : ℝ) (hv : 0 < v) :
    let r := M.meanReversion
    let c := Real.exp (-r*(t:ℝ))
    let A := fun z : ℝ => (1/r) * (∫ u in (0:ℝ)..z, ψ u/u)
    let E := fun w => Real.exp (v*c*M.stochasticIntegral t w)
    Integrable E P ∧ (∫ w, E w ∂P) = Real.exp (A v-A (c*v)) := by
  let r := M.meanReversion
  let c := Real.exp (-r*(t:ℝ))
  let A := fun z : ℝ => (1/r) * (∫ u in (0:ℝ)..z, ψ u/u)
  let F := fun n => gouItoApprox M.driver.X r n t
  let R := fun u n => ∑ k ∈ Finset.range (n+1), ((t:ℝ)/((n:ℝ)+1)) *
    ψ (u * Real.exp (-r*((t:ℝ)-(t:ℝ)*((k:ℝ)/((n:ℝ)+1)))))
  have hLoc := Kyprianou.Ch08.StageB.source_gou_log_jumps_give_local_psi_quotient
    Ω P M.driver ψ hψ hLog
  have hCv := Kyprianou.Ch08.StageB.source_result81_law_laplace_convex Ω P M.driver ψ hψ
  have hCψ : ContinuousOn ψ (Ioi 0) := by
    simpa only [interior_Ici] using hCv.continuousOn_interior
  have hEx (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :=
    Kyprianou.Ch08.StageB.source_gou_exponential_ito_mesh_mgf
      Ω P M.driver ψ hψ r u hu t n
  have hR (u : ℝ) (hu : 0 < u) : Tendsto (R u) atTop (𝓝 (A u-A (c*u))) := by
    let T := fun s : ℝ => u*Real.exp (-r*((t:ℝ)-s))
    have hT : Continuous T :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have hArg : MapsTo T (Icc 0 (t:ℝ)) (Ioi 0) :=
      fun _ _ => mul_pos hu (Real.exp_pos _)
    have hJ : ContinuousOn (ψ ∘ T) (Icc 0 (t:ℝ)) :=
      hCψ.comp hT.continuousOn hArg
    have hl := Kyprianou.Ch08.StageB.continuous_left_mesh_integral
      (ψ ∘ T) (t:ℝ) t.coe_nonneg hJ
    have he := Kyprianou.Ch08.StageB.ou_exponential_primitive_substitution
      ψ r u t M.positiveMeanReversion hu hCψ hLoc
    change (∫ s in (0:ℝ)..(t:ℝ), (ψ ∘ T) s) = A u-A (c*u) at he
    rw [he] at hl
    exact hl
  have hE (u : ℝ) (hu : 0 < u) : Tendsto
      (fun n => ∫ w, Real.exp ((u*c)*F n w) ∂P) atTop (𝓝 (Real.exp (A u-A (c*u)))) := by
    have hh := Real.continuous_exp.continuousAt.tendsto.comp (hR u hu)
    change Tendsto (fun n => Real.exp (R u n)) atTop _ at hh
    convert hh using 1
    funext n
    exact (hEx u hu.le n).2
  have hX (t : ℝ≥0) : Measurable (M.driver.X t) := by
    have hP := Kyprianou.Ch08.StageB.sourceRestrictedFutureProductV1
      (I := ℝ≥0) (E := ℝ) P M.driver M.filtration M.filtrationIsCompletedNatural
    exact (hP.1 t t le_rfl).mono (M.filtration.le t) le_rfl
  have hMF (n : ℕ) : Measurable (F n) := by
    unfold F gouItoApprox
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.mul ((hX _).sub (hX _))
  have hConv : TendstoInMeasure P F atTop (M.stochasticIntegral t) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simpa only [Real.norm_eq_abs] using M.integralIsIto.2 t ε hε
  have hv2 : 0 < 2*v := by positivity
  have hs (n : ℕ) : Integrable (fun w => Real.exp ((2*(v*c))*F n w)) P := by
    rw [show 2*(v*c) = (2*v)*c by ring]
    exact (hEx (2*v) hv2.le n).1
  have h2 := hE (2*v) hv2
  rw [show (2*v)*c = 2*(v*c) by ring] at h2
  exact Kyprianou.Ch08.StageB.exponential_moment_limit_from_doubled_moments P
    hMF hConv (v*c) _ _ hs h2 (hE v hv)
