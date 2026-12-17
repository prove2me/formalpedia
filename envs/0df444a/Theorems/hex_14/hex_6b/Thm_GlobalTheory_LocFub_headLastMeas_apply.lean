-- Prove2me | Theorems.hex_14.hex_6b.Thm_GlobalTheory_LocFub_headLastMeas_apply
-- name    : GlobalTheory.LocFub.headLastMeas_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:19:39.870429+00:00
-- url     : https://prove2.me/theorems/146b83cd-6da9-5fa2-8cd9-536e1c64564f
-- title:
--   Loc Fub: head Last Meas apply
-- statement:
--   The Loc Fub construction uses the head Last Meas apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLastMeasMeasurePreserving.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLastMeasMeasurePreserving.lean#L40-L40

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving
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

theorem GlobalTheory.LocFub.headLastMeas_apply (n : ℕ) (v : V (n + 1)) : headLastMeas n v = (headL n v, v (Fin.last n)) := by sorry
