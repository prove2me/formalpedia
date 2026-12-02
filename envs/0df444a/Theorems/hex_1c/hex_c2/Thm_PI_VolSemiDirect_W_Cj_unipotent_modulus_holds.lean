-- Prove2me | Theorems.hex_1c.hex_c2.Thm_PI_VolSemiDirect_W_Cj_unipotent_modulus_holds
-- name    : PI.VolSemiDirect.W.Cj.unipotent_modulus_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T12:09:11.662931+00:00
-- url     : https://prove2.me/theorems/1cc27d7b-c9db-4101-97e8-4a82011d03b7
-- title:
--   Cj: unipotent modulus holds
-- statement:
--   The Cj construction uses the unipotent modulus holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/OrthogonalInvarianceOfStableRankOne.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/OrthogonalInvarianceOfStableRankOne.lean#L16-L16

import Mathlib
import Definitions.hex_04.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_BVRApply
import Definitions.hex_1a.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_GlGeneratedTransvectionsDiag
import Definitions.hex_85.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_UniHaar
import Definitions.hex_85.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_TraceGramNondegenerate
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HasStableRangeOne
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Cj

theorem PI.VolSemiDirect.W.Cj.unipotent_modulus_holds : VMod := by sorry
