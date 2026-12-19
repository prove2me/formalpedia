-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.compression_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:54.946598+00:00
-- url     : https://prove2.me/submissions/674ef818-e030-41de-84ab-00008117dc06

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! Common finite compressions in the genuine trace norm. Limits are taken
at already-existing operators; no completeness of HermitianTC is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

theorem solution {m : ℕ} (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E)
    {T : HermitianTC E} (hT : Positive T) :
    realTrace (sandwichMap U.toContinuousLinearMap.adjoint T) ≤ realTrace T := by
  have hn := sandwichMap_contraction U.toContinuousLinearMap.adjoint
    (by simpa using isometry_norm_le U) T
  change traceNorm _ ≤ traceNorm _ at hn
  rw [(sandwichMap_positive _ hT).traceNorm_eq, hT.traceNorm_eq] at hn
  exact hn
