-- Prove2me | solution 1 for CVQKD.Security.withAbort_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:57.283336+00:00
-- url     : https://prove2.me/submissions/56358729-91ad-40f2-b0b0-fcf1a5c34ebd

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section

/-! Positivity, actual retained marginals and exact total mass for the literal
joint-key/abort state. These establish that the distance endpoint compares
physical subnormalised states and that no abort mass is silently discarded. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]

theorem solution {A J : Type*} [Fintype A] [Fintype J]
    (abort : A → HermitianTC E) (accepted : J → HermitianTC E) :
    realTrace (withAbort abort accepted) =
      (∑ a, realTrace (abort a)) + realTrace (diagonalAssembly accepted) := by
  simp only [withAbort, diagonalAssembly_trace, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
