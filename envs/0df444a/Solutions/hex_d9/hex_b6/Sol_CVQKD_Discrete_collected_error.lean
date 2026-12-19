-- Prove2me | solution 1 for CVQKD.Discrete.collected_error
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:28:27.593997+00:00
-- url     : https://prove2.me/submissions/6cd85264-c7f0-4d0d-a4f1-c2b2b46975c2

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_82.hex_91.Def_CVQKD_Discrete_Assembly_Measurable
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a4.hex_6c.Thm_CVQKD_Discrete_assembled_meas
import Theorems.hex_0f.hex_47.Thm_CVQKD_Discrete_combined_mass
import Theorems.hex_39.hex_0c.Thm_CVQKD_Discrete_row_error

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
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (U : J → ModeUnitary n)

theorem solution [IsProbabilityMeasure μ] {b : X → ℂ}
    {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G)
    {c t : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c)
    (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (hp : ∀ᵐ x ∂μ,
      (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) (F x - G x) r y))) ≤
        ENNReal.ofReal (Real.pi^n * t)) :
    (∫⁻ z, ∑ j, mass (W j
      (assembled T L U μ b F z j - assembled T L U μ b G z j)) ∂sampleMeasure n m) ≤
        ENNReal.ofReal (c*t) := by
  let p (j : J) (r : Words n m) (x : X) :=
    ∫⁻ y, mass (W j (testedRow T L (U j) (fun u => F u - G u) r y x))
  refine combined_mass (a := assembled T L U μ b F) (b := assembled T L U μ b G)
    (assembled_meas T L U hb.1 hf.1) (assembled_meas T L U hb.1 hg.1)
    W p (le_trans (integral_nonneg (fun _ => sq_nonneg _)) hc)
    (fun j r => row_error T L U hb hf hg hc (W j) j r) ?_
  filter_upwards [hp] with x hx
  refine le_trans ?_ hx
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro r _
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ T.accepted r
  · exact le_of_eq (by simp only [testedRow,if_pos hy])
  · simp [testedRow,hy,mass]
