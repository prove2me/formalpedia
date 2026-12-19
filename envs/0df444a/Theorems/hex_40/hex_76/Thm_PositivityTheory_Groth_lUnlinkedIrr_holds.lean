-- Prove2me | Theorems.hex_40.hex_76.Thm_PositivityTheory_Groth_lUnlinkedIrr_holds
-- name    : PositivityTheory.Groth.lUnlinkedIrr_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:35:39.016012+00:00
-- url     : https://prove2.me/theorems/40765192-f357-58ef-90db-1487b545e20d
-- title:
--   Groth: l Unlinked Irr holds
-- statement:
--   The Groth construction uses the l Unlinked Irr holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/EssSquareIntegrableSegmentsHolds.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/EssSquareIntegrableSegmentsHolds.lean#L11-L12

import Mathlib
import Definitions.hex_4f.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_45.hex_49.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_HeadSeg
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_bd.hex_68.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_EssSquareIntegrableSegmentsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Groth

theorem PositivityTheory.Groth.lUnlinkedIrr_holds (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    GlobalTheory.BZSeg.LUnlinkedIrr k := by sorry
