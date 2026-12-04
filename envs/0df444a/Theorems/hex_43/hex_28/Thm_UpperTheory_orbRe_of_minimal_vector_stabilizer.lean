-- Prove2me | Theorems.hex_43.hex_28.Thm_UpperTheory_orbRe_of_minimal_vector_stabilizer
-- name    : UpperTheory.orbRe_of_minimal_vector_stabilizer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:12:45.036487+00:00
-- url     : https://prove2.me/theorems/432862d5-c35b-52a8-86f5-1c510839a8c3
-- title:
--   Upper Theory: orb Re of minimal vector stabilizer
-- statement:
--   The Upper Theory construction uses the orb Re of minimal vector stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/OrbReOfMinimalVectorStabilizer.lean#L20-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/OrbReOfMinimalVectorStabilizer.lean#L20-L72

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Definitions.hex_78.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrbReOfMinimalVectorStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Pointwise UpperTheory.V UpperTheory.V.KT UpperTheory.V.Af.BA

theorem UpperTheory.orbRe_of_minimal_vector_stabilizer :
    UpperTheory.V.Af.BA.FixOrb → UpperTheory.V.Af.BA.ReInv → UpperTheory.V.Af.BA.ActRe → UpperTheory.V.Af.BA.SpanRe → UpperTheory.V.Af.BA.MinOrb → UpperTheory.V.Af.BA.MinStab → UpperTheory.V.Af.BA.OrbRe := by sorry
