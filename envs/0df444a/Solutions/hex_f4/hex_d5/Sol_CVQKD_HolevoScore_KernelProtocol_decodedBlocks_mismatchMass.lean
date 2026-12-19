-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.decodedBlocks_mismatchMass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:27:43.273484+00:00
-- url     : https://prove2.me/submissions/bc39d441-ccc9-4f66-b384-93e421a05858

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_42.hex_bf.Def_CVQKD_HolevoScore_Kernel_Correctness
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_42.hex_24.Thm_CVQKD_HolevoScore_KernelProtocol_badKernel_eq_guess_mask
import Theorems.hex_a9.hex_7c.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_trace_eq
import Theorems.hex_e7.hex_48.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_refineSome_unequal_weight
import Theorems.hex_2d.hex_79.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_weighted_mapDensity_trace

noncomputable section

section
/-! The actual decoded raw string is retained before hashing. Every marginal
and mismatch identity is derived from the existing accepted/bad kernels. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)

/-- A missing actual decoder output has zero accepted weight. -/
private theorem acceptedKernel_guess_none (i : RawTargets n × P.PublicTranscript) (xy : Records n)
    (hnone : P.guess i.1 xy = none) : P.acceptedKernel.weight i xy = 0 := by
  simp only [acceptedKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  apply Finset.sum_eq_zero
  intro a _
  apply if_neg
  rintro ⟨ha,ho⟩
  have hz : a.1 = i.1 := congrArg Prod.fst ho
  rcases ha with ⟨_,zhat,hguess,_,_⟩
  rw [hz, hnone] at hguess
  cases hguess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
end CVQKD.HolevoScore.KernelProtocol
end

/-! The actual decoded raw string is retained before hashing. Every marginal
and mismatch identity is derived from the existing accepted/bad kernels. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

theorem solution {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) :
    mismatchMass (P.decodedBlocks w) =
      ∑ i, realTrace (P.badKernel.mapDensity w (recordMeasure n) i) := by
  let c (i : RawTargets n × (RawTargets n × P.PublicTranscript)) : ℝ :=
    if i.1 = i.2.1 then 0 else 1
  have hm : mismatchMass (P.decodedBlocks w) =
      ∑ i, c i * realTrace (P.decodedKernel.mapDensity w (recordMeasure n) i) := by
    simp only [mismatchMass, decodedBlocks, diagonalAssembly_trace, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro z _
    by_cases haz : a = z <;> simp [c, haz]
  have hw (xy : Records n) : (∑ i, c i * P.decodedKernel.weight i xy) =
      ∑ i, P.badKernel.weight i xy := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, ite_mul, zero_mul, one_mul]
    change (∑ a, if a = i.1 then 0 else
      (P.acceptedKernel.refineSome (fun i => P.guess i.1)
        (fun i => P.measurable_guess i.1)).weight (a,i) xy) = _
    have hsplit := FiniteClassicalKernel.refineSome_unequal_weight P.acceptedKernel
      (fun i => P.guess i.1) (fun i => P.measurable_guess i.1)
      P.acceptedKernel_guess_none (fun i => i.1) i xy
    simpa only [FiniteClassicalKernel.refineSome] using
      hsplit.trans (P.badKernel_eq_guess_mask i xy).symm
  rw [hm, FiniteClassicalKernel.weighted_mapDensity_trace _ c hi hp,
    FiniteClassicalKernel.mapDensity_trace_eq _ hi hp]
  simp only [hw]
