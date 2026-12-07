-- Prove2me | Theorems.hex_06.hex_4b.Thm_GlobalTheory_HSChoice_Check_shortLat_std
-- name    : GlobalTheory.HSChoice.Check.shortLat_std
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:50:25.29691+00:00
-- url     : https://prove2.me/theorems/064b9c70-28fd-53a4-a024-3b6ff83b822a
-- title:
--   Check: short Lat std
-- statement:
--   The Check construction uses the short Lat std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L112-L114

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

theorem GlobalTheory.HSChoice.Check.shortLat_std (M : ℕ) : ShortLat (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ) (fun _ => 1) 1 := by sorry
