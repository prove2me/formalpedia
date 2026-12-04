-- Prove2me | Theorems.hex_25.hex_a6.Thm_UpperTheory_bddFix_of_bounded_complex
-- name    : UpperTheory.bddFix_of_bounded_complex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:10:58.481766+00:00
-- url     : https://prove2.me/theorems/25a6052d-c3ce-5605-af4c-9c39b7eab984
-- title:
--   Upper Theory: bdd Fix of bounded complex
-- statement:
--   The Upper Theory construction uses the bdd Fix of bounded complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/BddFixOfBoundedComplex.lean#L6-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/BddFixOfBoundedComplex.lean#L6-L70

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycSimp
import Definitions.hex_df.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Faceexact
import Definitions.hex_eb.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BddFixOfBoundedComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open UpperTheory.V UpperTheory.V.Af.BA UpperTheory.V.KT Pointwise

theorem UpperTheory.bddFix_of_bounded_complex :
    UpperTheory.V.Af.BA.BddCx → UpperTheory.V.Af.BA.GoodRe → UpperTheory.V.Af.BA.ActRe → UpperTheory.V.Af.BA.SpanRe → UpperTheory.V.Af.BA.OrbRe → UpperTheory.V.Af.BA.MinStab → UpperTheory.V.Af.BA.BddFix := by sorry
