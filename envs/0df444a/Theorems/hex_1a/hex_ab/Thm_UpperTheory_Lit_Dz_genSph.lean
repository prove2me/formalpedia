-- Prove2me | Theorems.hex_1a.hex_ab.Thm_UpperTheory_Lit_Dz_genSph
-- name    : UpperTheory.Lit.Dz.genSph
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:40:25.079742+00:00
-- url     : https://prove2.me/theorems/1aab5a5b-d1a0-570b-99b3-8b49f60de8a6
-- title:
--   Dz: gen Sph
-- statement:
--   The Dz construction uses the gen Sph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DzNarrow.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DzNarrow.lean#L33-L44

import Definitions.hex_8d.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_NarrowBigHolds
import Definitions.hex_bc.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MultiIrr
import Definitions.hex_a3.hex_5d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DzNarrow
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
open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands Matrix DiscreteGroups.sglob.DzType
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Dz
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.Lit.Dz.genSph : GenSph := by sorry
