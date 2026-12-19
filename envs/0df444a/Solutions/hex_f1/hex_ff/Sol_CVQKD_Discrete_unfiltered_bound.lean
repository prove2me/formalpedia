-- Prove2me | solution 1 for CVQKD.Discrete.unfiltered_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:53.699656+00:00
-- url     : https://prove2.me/submissions/20606b06-95ad-4d9f-be66-c8b5b64d6ba5

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_e1.hex_60.Thm_CVQKD_Discrete_bobAmplitude_density
import Theorems.hex_34.hex_40.Thm_CVQKD_Discrete_bobFactor_le
import Theorems.hex_0f.hex_03.Thm_CVQKD_Discrete_rankSum_le
import Theorems.hex_61.hex_b2.Thm_CVQKD_Discrete_rotated_frame
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

private theorem single_row {v : J → H} {c : ℝ} {ρ : HermitianTC H} (ht : realTrace ρ = 1)
    (h : (∑ j, rankOne ℂ (v j) (v j)) ≤ c • operator ρ) (j : J) :
    ‖v j‖^2 ≤ c := by
  have hp : Positive (c • ρ - ∑ j, rankOneHermitian (v j)) := by
    rw [← operator_le_iff_positive_sub,map_smul,map_sum]
    exact h
  have hh := hp.trace_nonneg
  simp only [map_sub,map_smul,map_sum,rankOneHermitian_trace,smul_eq_mul,ht,mul_one] at hh
  exact (Finset.single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (sub_nonneg.mp hh)

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)
include hΛ hn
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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)
include hΛ hn

theorem solution (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (r : Words n m) (y : Outcome n) :
    ‖rotatedRow L U (originalWave n Λ) r y‖^2 ≤ frameConstant n L := by
  let V := secondQuantizationEquiv U
  let t := outcomeAction n U y
  let A := bobAmplitude n Λ t
  let v (k : Words n m) := A (star (V (aliceSample L k)))
  have hb : (∑ k, rankOne ℂ (v k) (v k)) ≤
      frameConstant n L • operator (bobConditional n Λ t) := by
    rw [bobAmplitude_density hΛ]
    exact rankSum_le v A _ (rotated_frame L V A)
  change ‖bobFactor Λ t • v r‖^2 ≤ _
  rw [norm_smul,mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (bobFactor_le hΛ t)).trans
    (single_row (bobConditional_trace n hn Λ hΛ t) hb r)
