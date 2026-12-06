-- Prove2me | Theorems.hex_2a.hex_b4.Thm_GlobalTheory_T_admissibleComplementTwo_along_family
-- name    : GlobalTheory.T.admissibleComplementTwo_along_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:26:04.423596+00:00
-- url     : https://prove2.me/theorems/2ab4de4f-4a69-5483-a503-30ec66e08b77
-- title:
--   T: admissible Complement Two along family
-- statement:
--   The T construction uses the admissible Complement Two along family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleComplementTwoAlongFamilyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleComplementTwoAlongFamilyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_dc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleComplementTwoAlongFamily
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_37.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleComplementTwoAlongFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissibleComplementTwo_along_family : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → TuSize Fm → DGamSize Fm → Formalism.MainNotions.WeightDegreeSizes.FamilySecondComplementInputs Fm := by sorry
