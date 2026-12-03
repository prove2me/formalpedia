-- Prove2me | Theorems.hex_44.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqEx_germEval_oneStandardPoint_self
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEqEx.germEval_oneStandardPoint_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T03:55:44.531011+00:00
-- url     : https://prove2.me/theorems/445d6613-6b38-54a3-8337-438bf3b81fbe
-- title:
--   Row Tie PCEq Ex: germ Eval one Standard Point self
-- statement:
--   The Row Tie PCEq Ex construction uses the germ Eval one Standard Point self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqEx.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqEx.lean#L21-L29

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
open Formalism.L2.FormalSeriesBounds.RowTiePCEqEx
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEqEx.germEval_oneStandardPoint_self (f : PS C 1 dd) : ev (n := 1) ![pt C dd 0] f = f := by sorry
