-- Prove2me | Theorems.hex_12.hex_13.Thm_GlobalTheory_CompHt_Test_isShortGen_std
-- name    : GlobalTheory.CompHt.Test.isShortGen_std
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:33.318845+00:00
-- url     : https://prove2.me/theorems/121370bf-5d3b-52cd-934b-46daed727ac5
-- title:
--   Test: is Short Gen std
-- statement:
--   The Test construction uses the is Short Gen std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L76-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsChowFormIntLineZero.lean#L76-L88

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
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
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.Test
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt GlobalTheory.CompHt
open scoped ENNReal

theorem GlobalTheory.CompHt.Test.isShortGen_std (N : ℕ) : IsShortGen (stdNorm N) (stdLat N) (Pi.basisFun ℚ (Fin N)) 1 := by sorry
