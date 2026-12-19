-- Prove2me | solution 1 for CVQKD.Discrete.coherent_smul
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:57.823125+00:00
-- url     : https://prove2.me/submissions/d0d31956-2a0c-47cf-8cfe-2b2109226dbc

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Theorems.hex_3b.hex_30.Thm_CVQKD_Continuous_integrated_sqrt_mul_le
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
omit [CompleteSpace H]

theorem solution {b : X → ℂ} {v : X → H} (hb : MemLp b 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => b x • v x) μ ∧
    ‖∫ x, b x • v x ∂μ‖^2 ≤
      (∫ x, ‖b x‖^2 ∂μ) * (∫ x, ‖v x‖^2 ∂μ) := by
  have bi := (memLp_two_iff_integrable_sq_norm hb.1).mp hb
  have vi := (memLp_two_iff_integrable_sq_norm hv.1).mp hv
  obtain ⟨hi,hc⟩ := CVQKD.Continuous.integrated_sqrt_mul_le bi vi
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall (fun _ => sq_nonneg _))
  have he (x : X) : Real.sqrt (‖b x‖^2 * ‖v x‖^2) = ‖b x • v x‖ := by
    rw [← mul_pow,Real.sqrt_sq (by positivity),norm_smul]
  simp_rw [he] at hi hc
  refine ⟨(integrable_norm_iff (hb.1.smul hv.1)).mp hi,?_⟩
  have h := (norm_integral_le_integral_norm (fun x => b x • v x)).trans hc
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
