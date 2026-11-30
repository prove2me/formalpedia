-- Prove2me | Theorems.hex_09.hex_f2.Thm_PI_LocHerm_Glue_pair_of
-- name    : PI.LocHerm.Glue.pair_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:56:57.470483+00:00
-- url     : https://prove2.me/theorems/09f2ceef-d61f-4768-a706-f9f3c8b095ef
-- title:
--   Glue: pair of
-- statement:
--   The Glue construction uses the pair of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/MemOfProjEqZero.lean#L49-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/MemOfProjEqZero.lean#L49-L148

import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
import Definitions.hex_22.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_MemOfProjEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.Glue
set_option linter.deprecated false

theorem PI.LocHerm.Glue.pair_of (hR : Riesz) (hS : Scale) (hO : PI.LocHerm.LocOProj) : Pair := by sorry
