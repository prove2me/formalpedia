-- Prove2me | Theorems.hex_3a.hex_19.Thm_Formalism_L2_FormalSeriesBounds_addCvSelf_of
-- name    : Formalism.L2.FormalSeriesBounds.addCvSelf_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:46:03.17216+00:00
-- url     : https://prove2.me/theorems/3a19de62-c701-5ae6-a5b0-3b044dfded62
-- title:
--   Formal Series Bounds: add Cv Self of
-- statement:
--   The Formal Series Bounds construction uses the add Cv Self of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAddCvSelf.lean#L191-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAddCvSelf.lean#L191-L218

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
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)

theorem Formalism.L2.FormalSeriesBounds.addCvSelf_of (hG : GermIAllSt) : AddCvSelfSt := by sorry
