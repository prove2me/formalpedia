-- Prove2me | Theorems.hex_18.hex_52.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_first_vanishing_of_unit_smul
-- name    : Formalism.L2.FormalSeriesBounds.SelfAdjointTop.first_vanishing_of_unit_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:52.29325+00:00
-- url     : https://prove2.me/theorems/18526af6-29bb-54b3-ba2b-b975cae8087c
-- title:
--   Self Adjoint Top: first vanishing of unit smul
-- statement:
--   The Self Adjoint Top construction uses the first vanishing of unit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RankMaximalSelfCore.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RankMaximalSelfCore.lean#L86-L95

import Definitions.hex_6a.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_UncurryLinearCombination
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_32.hex_e9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelfCuts
import Definitions.hex_3c.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfCore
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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.SelfAdjointTop
open MaximalIdealCongruence
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.SelfAdjointTop.first_vanishing_of_unit_smul (Y : FBChart C V O dd) {c : C} (hc : ¬ V.MM c) (hc0 : V.Ge 0 c) {u : Fin dd → C}
    (h : Y.FirstVanishingAt fun i => c * u i) : Y.FirstVanishingAt u := by sorry
