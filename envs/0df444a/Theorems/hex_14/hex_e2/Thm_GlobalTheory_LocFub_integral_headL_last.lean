-- Prove2me | Theorems.hex_14.hex_e2.Thm_GlobalTheory_LocFub_integral_headL_last
-- name    : GlobalTheory.LocFub.integral_headL_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:18:40.575291+00:00
-- url     : https://prove2.me/theorems/14e2c6b2-f064-5ca8-8734-326b232efb44
-- title:
--   Loc Fub: integral head L last
-- statement:
--   The Loc Fub construction uses the integral head L last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLastMeasMeasurePreserving.lean#L49-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLastMeasMeasurePreserving.lean#L49-L61

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LocFub
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocFub

theorem GlobalTheory.LocFub.integral_headL_last {n : ℕ} (F : V n → ℂ → ℝ)
    (hF : Integrable (fun v : V (n + 1) => F (headL n v) (v (Fin.last n)))) :
    Integrable (fun w => ∫ x, F w x) ∧ ∫ v, F (headL n v) (v (Fin.last n)) = ∫ w, ∫ x, F w x := by sorry
