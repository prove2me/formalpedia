-- Prove2me | Theorems.hex_3b.hex_c5.Thm_GlobalTheory_HSChoice_Check_join_eval
-- name    : GlobalTheory.HSChoice.Check.join_eval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:50:44.758513+00:00
-- url     : https://prove2.me/theorems/3bc54b59-986b-55e6-af96-63394a4091ee
-- title:
--   Check: join eval
-- statement:
--   The Check construction uses the join eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L124-L127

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

theorem GlobalTheory.HSChoice.Check.join_eval {R : Type} [CommRing R] (v : Fin 1 → Fin 2 → R) (u : Fin 2 → R) :
    eval (join v u) (det2 R) = v 0 0 * u 1 - v 0 1 * u 0 := by sorry
