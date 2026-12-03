-- Prove2me | Theorems.hex_1f.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_exDer_holds
-- name    : Formalism.L2.FormalSeriesBounds.exDer_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T03:55:50.697243+00:00
-- url     : https://prove2.me/theorems/1fefedb1-f60d-5638-8d91-028a987c3bf1
-- title:
--   Formal Series Bounds: ex Der holds
-- statement:
--   The Formal Series Bounds construction uses the ex Der holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqEx.lean#L156-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqEx.lean#L156-L252

import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2
import Definitions.hex_03.hex_9e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open PartialDerivEval RowTiePCEqM
open RowTiePCEqEx

theorem Formalism.L2.FormalSeriesBounds.exDer_holds {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
    (Y : FBChart C V O dd) : ExDerSt Y := by sorry
