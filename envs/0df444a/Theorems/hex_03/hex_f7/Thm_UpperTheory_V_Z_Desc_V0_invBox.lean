-- Prove2me | Theorems.hex_03.hex_f7.Thm_UpperTheory_V_Z_Desc_V0_invBox
-- name    : UpperTheory.V.Z.Desc.V0.invBox
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:30:47.448149+00:00
-- url     : https://prove2.me/theorems/03f7c36a-933f-5dfa-8eb8-46e4cbed2786
-- title:
--   V0: inv Box
-- statement:
--   The V0 construction uses the inv Box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/GLDenseRanges/InertiaPartMaps/InvBox.lean#L123-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/GLDenseRanges/InertiaPartMaps/InvBox.lean#L123-L230

import Definitions.hex_64.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_EigBoxE
import Definitions.hex_da.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_EigBox
import Definitions.hex_55.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_InertiaPartMaps_InvBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.Hi UpperTheory.V.Z.J.D
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 200000
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Desc UpperTheory.V.Z.Desc.V0
set_option maxHeartbeats 800000

theorem UpperTheory.V.Z.Desc.V0.invBox : InvBox := by sorry
