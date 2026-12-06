-- Prove2me | Theorems.hex_06.hex_75.Thm_Formalism_MainStatements_RowRest_uniqOfPin
-- name    : Formalism.MainStatements.RowRest.uniqOfPin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:52.183792+00:00
-- url     : https://prove2.me/theorems/06759856-3d2e-5548-ad62-0f688d85aafc
-- title:
--   Row Rest: uniq Of Pin
-- statement:
--   The Row Rest construction uses the uniq Of Pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/UniformRestrictionOfFiniteEnergy.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/UniformRestrictionOfFiniteEnergy.lean#L7-L7

import Definitions.hex_3f.hex_74.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfEnergy
import Definitions.hex_99.hex_bf.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_CovarianceFormula
import Definitions.hex_01.hex_2b.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_RankOneTermInvariant
import Definitions.hex_81.hex_c5.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfFiniteEnergy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest

theorem Formalism.MainStatements.RowRest.uniqOfPin : UniqOfPin := by sorry
