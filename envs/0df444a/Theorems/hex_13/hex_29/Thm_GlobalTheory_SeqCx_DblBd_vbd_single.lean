-- Prove2me | Theorems.hex_13.hex_29.Thm_GlobalTheory_SeqCx_DblBd_vbd_single
-- name    : GlobalTheory.SeqCx.DblBd.vbd_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:03.233986+00:00
-- url     : https://prove2.me/theorems/13298b66-c1c3-545c-9508-3812066ae43a
-- title:
--   Dbl Bd: vbd single
-- statement:
--   The Dbl Bd construction uses the vbd single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqDoubleComplexBoundaryRelations.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqDoubleComplexBoundaryRelations.lean#L18-L22

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_13.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
import Definitions.hex_31.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqDoubleComplexBoundaryRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.DblBd

theorem GlobalTheory.SeqCx.DblBd.vbd_single (V W : Type) (z : List V × List W) :
    vbd V W (Finsupp.single z 1) =
      ∑ j ∈ Finset.range z.2.length, (-1 : ℤ) ^ j • Finsupp.single (z.1, z.2.eraseIdx j) (1 : ℤ) := by sorry
