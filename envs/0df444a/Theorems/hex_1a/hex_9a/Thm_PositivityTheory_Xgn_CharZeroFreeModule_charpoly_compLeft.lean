-- Prove2me | Theorems.hex_1a.hex_9a.Thm_PositivityTheory_Xgn_CharZeroFreeModule_charpoly_compLeft
-- name    : PositivityTheory.Xgn.CharZeroFreeModule.charpoly_compLeft
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:56:29.802801+00:00
-- url     : https://prove2.me/theorems/1a9a0986-4e98-4833-9f6a-751cb2257a12
-- title:
--   Char Zero Free Module: charpoly comp Left
-- statement:
--   The Char Zero Free Module construction uses the charpoly comp Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean#L161-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean#L161-L175

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial

theorem PositivityTheory.Xgn.CharZeroFreeModule.charpoly_compLeft {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) (r : ℕ) :
    LinearMap.charpoly (f.compLeft (Fin r)) = f.charpoly ^ r := by sorry
