-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.decodedBlocks_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:39.750394+00:00
-- url     : https://prove2.me/submissions/6b0a931b-3a8f-43a1-bc2a-c0763cc024c4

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
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_69.hex_dc.Thm_CVQKD_HolevoScore_KernelProtocol_acceptedKernel_weight_partition
import Theorems.hex_42.hex_24.Thm_CVQKD_HolevoScore_KernelProtocol_badKernel_eq_guess_mask

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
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
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
omit [SeparableSpace E]

theorem solution (w : Records n → HermitianTC E) (z : RawTargets n) :
    P.decodedBlocks w (z,z) = diagonalAssembly (fun Q =>
      P.goodKernel.mapDensity w (recordMeasure n) (z,Q)) := by
  unfold decodedBlocks
  congr 1
  funext Q
  apply densityIntegral_congr_ae
  apply Eventually.of_forall
  intro xy
  change P.decodedKernel.weight (z,(z,Q)) xy • w xy = P.goodKernel.weight (z,Q) xy • w xy
  congr 1
  have h := P.acceptedKernel_weight_partition (z,Q) xy
  rw [P.badKernel_eq_guess_mask] at h
  change (if P.guess z xy = some z then P.acceptedKernel.weight (z,Q) xy else 0) = _
  by_cases hg : P.guess z xy = some z
  · simpa only [hg, if_true, add_zero] using h
  · simp only [hg, if_false] at h ⊢
    linarith
