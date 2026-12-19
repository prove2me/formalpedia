-- Prove2me | solution 1 for CVQKD.Discrete.Code.cell_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:26.02693+00:00
-- url     : https://prove2.me/submissions/7309f859-503b-4a94-8818-72657bcc76b1

import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_70.hex_64.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_operator_mono

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {V Tag : Type*} [Fintype V] [Fintype Tag] [DecidableEq Tag]
  (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

private theorem Code.checked_le (z : RawTargets n) (j : Public n t q V Tag) (x : Sample n m) :
    (correctR (D.checked T w hw tag)).weight (z,j) x ≤
      rawFactor n w j.2.1 * cellWeight D.blocks z j.1.1 x.1 := by
  have hp := hw.1 j.2.1
  have hc : 0 ≤ cellWeight D.blocks z j.1.1 x.1 := by
    unfold cellWeight
    split <;> simp
  have ha := mul_nonneg (show 0 ≤ rawFactor n w j.2.1 by unfold rawFactor; positivity) hc
  change D.weight T ((z,z),j.1) x * verifyWeight w tag z z j.2 ≤ _
  by_cases h : D.send z x.1 = j.1
  · have hs : announce n D.blocks q z x.1 = j.1.1 := congrArg Prod.fst h
    simp only [Code.weight,h,if_true,verifyWeight]
    split_ifs
    all_goals first | exact (by rw [zero_mul]; exact ha) | exact (by rw [mul_zero]; exact ha) |
      (simp only [rawFactor,cellWeight,hs,if_true]; ring_nf; exact le_rfl)
  · simpa only [Code.weight,h,if_false,zero_mul] using ha
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {V Tag : Type*} [Fintype V] [Fintype Tag] [DecidableEq Tag]
  (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)
open CVQKD.Discrete.Code

theorem solution {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x))
    (z : RawTargets n) (j : Public n t q V Tag) :
    operator ((correctR (D.checked T w hw tag)).mapDensity f (sampleMeasure n m) (z,j)) ≤
      rawFactor n w j.2.1 • operator (cellOutput D.blocks f z j.1.1) := by
  let K := correctR (D.checked T w hw tag)
  let a := rawFactor n w j.2.1
  let k := cellWeight D.blocks z j.1.1
  have ha : 0 ≤ a := div_nonneg (hw.1 _) (by positivity)
  have hk (y : Outcome n) : 0 ≤ k y := by unfold k cellWeight; split <;> simp
  have hu (y : Outcome n) : k y ≤ 1 := by unfold k cellWeight; split <;> simp
  have hi : Integrable (fun x : Sample n m => k x.1 • f x) (sampleMeasure n m) :=
    selectedDensity_integrable ((cell_measurable _ _ _).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall (fun x => hk x.1)) (Eventually.of_forall (fun x => hu x.1)) hf
  have hq := hp.mono fun x h => h.smul (hk x.1)
  unfold cellOutput
  rw [← map_smul, ← densityIntegral_smul hi hq ha]
  refine densityIntegral_operator_mono (K.integrable_weighted hf (z,j)) (hi.smul a)
    (selectedDensity_positive (Eventually.of_forall (K.nonneg (z,j))) hp)
    (hq.mono fun x h => h.smul ha) ?_
  filter_upwards [hp] with x hx
  simp only [selectedDensity,smul_smul,map_smul]
  exact smul_le_smul_of_nonneg_right (D.checked_le T w hw tag z j x)
    (by rw [nonneg_iff_isPositive]; exact hx)
