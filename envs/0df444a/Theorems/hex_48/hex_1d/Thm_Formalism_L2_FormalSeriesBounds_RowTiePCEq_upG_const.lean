-- Prove2me | Theorems.hex_48.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_const
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEq.upG_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:54:28.166147+00:00
-- url     : https://prove2.me/theorems/481d0f07-2d46-43e5-9037-b641760f8d47
-- title:
--   Row Tie PCEq: up G const
-- statement:
--   The Row Tie PCEq construction uses the up G const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L48-L50

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_84.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartTop
import Definitions.hex_7d.hex_53.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqOf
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
open Formalism.IncomingBounds PartialDerivEval
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RowTiePCEq
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEq.upG_const (g : Fin 2) {F : MvPowerSeries (I g) C} (hF : MvPowerSeries.constantCoeff F = 0) :
    MvPowerSeries.constantCoeff (upG g F) = 0 := by sorry
