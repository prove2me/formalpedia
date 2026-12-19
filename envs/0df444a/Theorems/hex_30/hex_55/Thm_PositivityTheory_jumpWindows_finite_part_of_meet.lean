-- Prove2me | Theorems.hex_30.hex_55.Thm_PositivityTheory_jumpWindows_finite_part_of_meet
-- name    : PositivityTheory.jumpWindows.finite_part_of_meet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:16:59.486106+00:00
-- url     : https://prove2.me/theorems/30553f1f-8321-5a3a-a74b-3978d73cb0eb
-- title:
--   jump Windows: finite part of meet
-- statement:
--   The jump Windows construction uses the finite part of meet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FinitePartOfMeet.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FinitePartOfMeet.lean#L6-L7

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_19.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfToL2MemIrreducible
import Definitions.hex_cd.hex_39.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FinitePartOfMeet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.jumpWindows

theorem PositivityTheory.jumpWindows.finite_part_of_meet : Meet → CuspidalIrreducibleSubrep := by sorry
