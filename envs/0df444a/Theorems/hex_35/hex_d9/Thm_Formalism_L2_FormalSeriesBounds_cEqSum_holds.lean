-- Prove2me | Theorems.hex_35.hex_d9.Thm_Formalism_L2_FormalSeriesBounds_cEqSum_holds
-- name    : Formalism.L2.FormalSeriesBounds.cEqSum_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:30:24.166975+00:00
-- url     : https://prove2.me/theorems/35d9a0ab-ce3d-549b-b795-f5656cd37fa7
-- title:
--   Formal Series Bounds: c Eq Sum holds
-- statement:
--   The Formal Series Bounds construction uses the c Eq Sum holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqSum2.lean#L180-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqSum2.lean#L180-L334

import Definitions.hex_7d.hex_53.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqOf
import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]
open RowTiePCEqSum

theorem Formalism.L2.FormalSeriesBounds.cEqSum_holds : CEqSumSt := by sorry
