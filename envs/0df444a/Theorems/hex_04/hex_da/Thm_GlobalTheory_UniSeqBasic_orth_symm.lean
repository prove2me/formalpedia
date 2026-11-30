-- Prove2me | Theorems.hex_04.hex_da.Thm_GlobalTheory_UniSeqBasic_orth_symm
-- name    : GlobalTheory.UniSeqBasic.orth_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:39:08.521677+00:00
-- url     : https://prove2.me/theorems/04daed91-3ce6-56df-9f6e-2f9d21956751
-- title:
--   Uni Seq Basic: orth symm
-- statement:
--   The Uni Seq Basic construction uses the orth symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedAndPermAndLinearEquivInvariantUniM.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedAndPermAndLinearEquivInvariantUniM.lean#L35-L36

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_76.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.UniSeqBasic

theorem GlobalTheory.UniSeqBasic.orth_symm (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    Symmetric (Orth R M) := by sorry
