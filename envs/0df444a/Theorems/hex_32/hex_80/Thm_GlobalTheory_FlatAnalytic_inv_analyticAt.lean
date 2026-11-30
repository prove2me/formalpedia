-- Prove2me | Theorems.hex_32.hex_80.Thm_GlobalTheory_FlatAnalytic_inv_analyticAt
-- name    : GlobalTheory.FlatAnalytic.inv_analyticAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:18.154799+00:00
-- url     : https://prove2.me/theorems/3280e03a-8adf-4622-a138-dff388d7c689
-- title:
--   Flat Analytic: inv analytic At
-- statement:
--   The Flat Analytic construction uses the inv analytic At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodFlatMapRealAnalytic.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodFlatMapRealAnalytic.lean#L17-L28

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatAnalytic
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem GlobalTheory.FlatAnalytic.inv_analyticAt {n : Type} [Fintype n] [DecidableEq n] {F : X → Matrix n n ℝ} {x : X}
    (hF : ∀ i j, AnalyticAt ℝ (fun y => F y i j) x) (hd : (F x).det ≠ 0) (i j : n) :
    AnalyticAt ℝ (fun y => (F y)⁻¹ i j) x := by sorry
