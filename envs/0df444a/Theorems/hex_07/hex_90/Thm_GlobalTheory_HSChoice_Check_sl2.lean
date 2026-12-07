-- Prove2me | Theorems.hex_07.hex_90.Thm_GlobalTheory_HSChoice_Check_sl2
-- name    : GlobalTheory.HSChoice.Check.sl2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:50:18.79961+00:00
-- url     : https://prove2.me/theorems/07904968-9144-580f-b009-3379642273a4
-- title:
--   Check: sl2
-- statement:
--   The Check construction uses the sl2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L116-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L116-L116

import Mathlib
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.ChowHt GlobalTheory.Adelic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.HSChoice
open GlobalTheory.HSChoice.Check

theorem GlobalTheory.HSChoice.Check.sl2 : ShortLat (1 : Matrix (Fin 2) (Fin 2) ℚ) (fun _ => 1) 1 := by sorry
