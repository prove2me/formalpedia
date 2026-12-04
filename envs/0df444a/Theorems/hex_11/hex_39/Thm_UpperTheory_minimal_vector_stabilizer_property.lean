-- Prove2me | Theorems.hex_11.hex_39.Thm_UpperTheory_minimal_vector_stabilizer_property
-- name    : UpperTheory.minimal_vector_stabilizer_property
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:13:37.217342+00:00
-- url     : https://prove2.me/theorems/11390e96-1e82-5691-bb62-9c3d5ea3da4d
-- title:
--   Upper Theory: minimal vector stabilizer property
-- statement:
--   The Upper Theory construction uses the minimal vector stabilizer property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/MinimalVectorStabilizerProperty.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/MinimalVectorStabilizerProperty.lean#L9-L37

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_3f.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
import Definitions.hex_81.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Exbasis
import Definitions.hex_9f.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MinimalVectorStabilizerProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped Pointwise

theorem UpperTheory.minimal_vector_stabilizer_property :
    UpperTheory.V.Af.BA.MinStab := by sorry
