-- Prove2me | Theorems.hex_20.hex_2e.Thm_GlobalTheory_SeqCx_ColDecomp_inj_pair
-- name    : GlobalTheory.SeqCx.ColDecomp.inj_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:20.310905+00:00
-- url     : https://prove2.me/theorems/202e7155-8ec2-5762-96c4-2e6f02812546
-- title:
--   Col Decomp: inj pair
-- statement:
--   The Col Decomp construction uses the inj pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqVerticalCycleIsBoundaryOfSlicesExact.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqVerticalCycleIsBoundaryOfSlicesExact.lean#L8-L10

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_1b.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqVerticalCycleIsBoundaryOfSlicesExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.ColDecomp

theorem GlobalTheory.SeqCx.ColDecomp.inj_pair {V W : Type} (l : List V) : Function.Injective (fun w : List W => (l, w)) := by sorry
