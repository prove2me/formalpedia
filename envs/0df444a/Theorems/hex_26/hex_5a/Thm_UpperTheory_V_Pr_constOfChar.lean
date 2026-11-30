-- Prove2me | Theorems.hex_26.hex_5a.Thm_UpperTheory_V_Pr_constOfChar
-- name    : UpperTheory.V.Pr.constOfChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:26:35.456118+00:00
-- url     : https://prove2.me/theorems/265abed8-0041-5b7c-82d9-a1d63fa5ddd2
-- title:
--   Pr: const Of Char
-- statement:
--   The Pr construction uses the const Of Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ConstOfChar.lean#L185-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ConstOfChar.lean#L185-L294

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_8e.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ConstOfAlg
import Definitions.hex_19.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NotIrrOfChar
import Definitions.hex_f7.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsCoordOfNotMatIrr
import Definitions.hex_6e.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ZetaReducibleRepEqSubInvAndIsUnit
import Definitions.hex_4b.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ConstOfChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial IsLocalRing UpperTheory.V.U3 UpperTheory.V.Pr

theorem UpperTheory.V.Pr.constOfChar :
    UpperTheory.V.Pr.ConstOfChar := by sorry
