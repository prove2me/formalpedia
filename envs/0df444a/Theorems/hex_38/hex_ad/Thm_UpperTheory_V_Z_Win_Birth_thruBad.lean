-- Prove2me | Theorems.hex_38.hex_ad.Thm_UpperTheory_V_Z_Win_Birth_thruBad
-- name    : UpperTheory.V.Z.Win.Birth.thruBad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:55:47.329645+00:00
-- url     : https://prove2.me/theorems/38ad1449-20a9-5d9a-a3a1-9c1919041a8b
-- title:
--   Birth: thru Bad
-- statement:
--   The Birth construction uses the thru Bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/ThruBadAlt.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/ThruBadAlt.lean#L48-L57

import Definitions.hex_51.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_ThruBad
import Definitions.hex_fd.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_SuppFacts
import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_ThruBadAlt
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
open NumberField IsDedekindDomain GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CuspRep GroundTheory.Global.SemiLocal UpperTheory.V.Z.Gam
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory.V.Z.Win.Birth

theorem UpperTheory.V.Z.Win.Birth.thruBad :
    UpperTheory.V.Z.Win.Birth.ThruBad := by sorry
