-- Prove2me | Theorems.hex_45.hex_cb.Thm_GlobalTheory_BadShare_Basic_isUp_iff_isUniUp
-- name    : GlobalTheory.BadShare.Basic.isUp_iff_isUniUp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:55:52.027719+00:00
-- url     : https://prove2.me/theorems/45cb9af0-a7ec-41a8-a830-244c98b1d18a
-- title:
--   Basic: is Up iff is Uni Up
-- statement:
--   The Basic construction uses the is Up iff is Uni Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharIdemOfIsSeries.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharIdemOfIsSeries.lean#L19-L27

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_36.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharIdemOfIsSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Basic
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
open Formalism.MainNotions.ArithmeticCylinders

theorem GlobalTheory.BadShare.Basic.isUp_iff_isUniUp (u : GG g N) : IsUp g N u ↔ IsUniUp u.val := by sorry
