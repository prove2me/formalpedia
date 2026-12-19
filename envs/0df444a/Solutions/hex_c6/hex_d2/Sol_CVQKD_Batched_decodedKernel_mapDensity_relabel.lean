-- Prove2me | solution 1 for CVQKD.Batched.decodedKernel_mapDensity_relabel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:59.462674+00:00
-- url     : https://prove2.me/submissions/eb95be21-7fb5-4510-a201-3fda42bed529

import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

section
open scoped CVQKD.Batched.LocalInst_CVQKD_Batched_Protocol
/-! The v0.25 classical map. Bob's complete batch precedes Alice's fixed
decoder. All rejections after that batch have one public form. The reused
`KernelProtocol` contains fixed protocol data, not the old message schedule. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)

private theorem acceptedKernel_weight_relabel (i : RawTargets n × Batch P) (xy : Records n) :
    (acceptedKernel P).weight i xy = P.acceptedKernel.weight (rawTranscriptEquiv P i) xy := by
  simp only [acceptedKernel, KernelProtocol.acceptedKernel, randomizedSelectionKernel,
    Set.mem_ofPred_eq]
  apply Finset.sum_congr rfl
  intro a _
  have he : P.output a.1 a.2 xy = rawTranscriptEquiv P i ↔ output P a.1 a.2 xy = i := by
    rw [← output_relabel]
    exact (rawTranscriptEquiv P).injective.eq_iff
  rw [he]

private theorem decodedKernel_weight_relabel (a z : RawTargets n) (Q : Batch P) (xy : Records n) :
    (decodedKernel P).weight (a,(z,Q)) xy =
      P.decodedKernel.weight (a,(z,transcriptEquiv P Q)) xy := by
  simp only [decodedKernel, KernelProtocol.decodedKernel, FiniteClassicalKernel.refineSome]
  rw [acceptedKernel_weight_relabel]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
end CVQKD.Batched
end

/-! The v0.25 classical map. Bob's complete batch precedes Alice's fixed
decoder. All rejections after that batch have one public form. The reused
`KernelProtocol` contains fixed protocol data, not the old message schedule. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
open scoped CVQKD.Batched.LocalInst_CVQKD_Batched_Protocol
omit [CompleteSpace E] [SeparableSpace E]

theorem solution (w : Records n → HermitianTC E)
    (a z : RawTargets n) (Q : Batch P) :
    (decodedKernel P).mapDensity w (recordMeasure n) (a,(z,Q)) =
      P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,transcriptEquiv P Q)) := by
  unfold FiniteClassicalKernel.mapDensity
  congr 1
  funext xy
  simp only [selectedDensity, decodedKernel_weight_relabel]
