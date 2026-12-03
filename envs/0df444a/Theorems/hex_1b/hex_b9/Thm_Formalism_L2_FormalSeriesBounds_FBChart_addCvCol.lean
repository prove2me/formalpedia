-- Prove2me | Theorems.hex_1b.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_FBChart_addCvCol
-- name    : Formalism.L2.FormalSeriesBounds.FBChart.addCvCol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:15:32.058675+00:00
-- url     : https://prove2.me/theorems/1bb9f818-a4fb-4802-8c5c-ef920ba84991
-- title:
--   FBChart: add Cv Col
-- statement:
--   The FBChart construction uses the add Cv Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAddCvSelf.lean#L57-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAddCvSelf.lean#L57-L119

import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd)

theorem Formalism.L2.FormalSeriesBounds.FBChart.addCvCol (hG : GermISt Y) : Y.rawCol.AddCvSt V := by sorry
