-- Prove2me | Theorems.hex_48.hex_3d.Thm_PositivityTheory_Xgn_CharZeroFreeModule_exists_simple_of_dvd
-- name    : PositivityTheory.Xgn.CharZeroFreeModule.exists_simple_of_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:45:45.607061+00:00
-- url     : https://prove2.me/theorems/483dc9c3-ffee-4a18-b975-01814df7b2e6
-- title:
--   Char Zero Free Module: exists simple of dvd
-- statement:
--   The Char Zero Free Module construction uses the exists simple of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean#L80-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean#L80-L103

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

theorem PositivityTheory.Xgn.CharZeroFreeModule.exists_simple_of_dvd {k : Type} [Field k] (p : k[X]) (hp : Irreducible p) (hm : p.Monic)
    (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M] [IsSemisimpleModule k[X] M],
    Module.finrank k M = n → p ∣ chi k M →
    ∃ T : Submodule k[X] M, IsSimpleModule k[X] T ∧ chi k T = p := by sorry
