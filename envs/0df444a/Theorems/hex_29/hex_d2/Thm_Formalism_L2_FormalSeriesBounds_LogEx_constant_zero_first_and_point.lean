-- Prove2me | Theorems.hex_29.hex_d2.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_first_and_point
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.constant_zero_first_and_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:42:44.139811+00:00
-- url     : https://prove2.me/theorems/29d290f3-4526-4fa0-9a32-acb0d5fcd9ea
-- title:
--   Log Ex: constant zero first and point
-- statement:
--   The Log Ex construction uses the constant zero first and point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L102-L106

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)

theorem Formalism.L2.FormalSeriesBounds.LogEx.constant_zero_first_and_point (B : Pt C 3 d) (hB : ∀ j, constantCoeff (B j) = 0) :
    Z0 (![pt C d 0, B] : Fin 2 → Pt C 3 d) := by sorry
