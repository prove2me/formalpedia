-- Prove2me | Theorems.hex_30.hex_d4.Thm_UpperTheory_V_Z_J_D_piIsot
-- name    : UpperTheory.V.Z.J.D.piIsot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:36:01.360684+00:00
-- url     : https://prove2.me/theorems/30d4e140-e1cb-57e1-b29b-976b57225063
-- title:
--   D: pi Isot
-- statement:
--   The D construction uses the pi Isot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/PiIsot.lean#L222-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/PiIsot.lean#L222-L225

import Definitions.hex_15.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_UnramifiedTrivialInertialType
import Definitions.hex_9f.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_PiIsot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.J.D
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.J UpperTheory.V.Z.J.D

theorem UpperTheory.V.Z.J.D.piIsot :
    BoxIsot → PiIrr → PiIsot := by sorry
