-- Prove2me | Theorems.hex_1e.hex_43.Thm_GlobalTheory_Div_SmoothLimsup_continuousAt_of_smoothOn
-- name    : GlobalTheory.Div.SmoothLimsup.continuousAt_of_smoothOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:32.936819+00:00
-- url     : https://prove2.me/theorems/1e434e4d-2cc1-4dac-bf7b-db6d4b1ee0ef
-- title:
--   Smooth Limsup: continuous At of smooth On
-- statement:
--   The Smooth Limsup construction uses the continuous At of smooth On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothContinuousLimsupExtEq.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothContinuousLimsupExtEq.lean#L12-L25

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_0f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.SmoothLimsup

theorem GlobalTheory.Div.SmoothLimsup.continuousAt_of_smoothOn {D : ℕ} {Y : Type} [TopologicalSpace Y]
    (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (S : Set Y) (u : Y → ℝ) (hS : IsOpen S)
    (hu : A.SmoothOn S u) {y : Y} (hy : y ∈ S) : ContinuousAt u y := by sorry
