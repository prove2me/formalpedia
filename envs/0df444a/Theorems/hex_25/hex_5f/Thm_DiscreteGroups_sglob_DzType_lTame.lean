-- Prove2me | Theorems.hex_25.hex_5f.Thm_DiscreteGroups_sglob_DzType_lTame
-- name    : DiscreteGroups.sglob.DzType.lTame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:40:09.097536+00:00
-- url     : https://prove2.me/theorems/255f1b4c-46d0-528e-97d6-bff5275dd513
-- title:
--   Dz Type: l Tame
-- statement:
--   The Dz Type construction uses the l Tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLTame.lean#L38-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLTame.lean#L38-L181

import Mathlib
import Definitions.hex_fe.hex_b6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTypeCut
import Definitions.hex_33.hex_ce.Def_Development_DiscreteGroups_GlobalIrreducibility_EigTranslate
import Definitions.hex_14.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTame
import Definitions.hex_13.hex_1b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzNormV
import Definitions.hex_01.hex_04.Def_Development_DiscreteGroups_GlobalIrreducibility_ContinuousResI
import Definitions.hex_24.hex_c4.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsIneOfVEqOne
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_9a.hex_6c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzApprox
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_c7.hex_f6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLTame
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.lTame : LTame := by sorry
