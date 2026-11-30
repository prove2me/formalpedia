-- Prove2me | Theorems.hex_1c.hex_e4.Thm_GlobalTheory_setIntegral_cube_prod
-- name    : GlobalTheory.setIntegral_cube_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:23.290493+00:00
-- url     : https://prove2.me/theorems/1ce4c08f-a8e8-5bef-b1c3-d04e7047a92f
-- title:
--   Global Theory: set Integral cube prod
-- statement:
--   The Global Theory construction uses the set Integral cube prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SizeIntegralsAndCardCompositions.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SizeIntegralsAndCardCompositions.lean#L7-L14

import Mathlib
import Definitions.hex_59.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizeIntegralsAndCardCompositions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open GlobalTheory

theorem GlobalTheory.setIntegral_cube_prod (a : ℕ) (S : Set ℝ) (f : Fin a → ℝ → ℝ) :
    ∫ τ in Set.pi Set.univ (fun _ : Fin a => S), ∏ i, f i (τ i) = ∏ i, ∫ t in S, f i t := by sorry
