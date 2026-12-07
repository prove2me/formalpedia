-- Prove2me | Theorems.hex_11.hex_11.Thm_GlobalTheory_T_extTrace_chart_indep
-- name    : GlobalTheory.T.extTrace_chart_indep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:23:14.002883+00:00
-- url     : https://prove2.me/theorems/111118cc-9ce3-5a9d-9347-638fe23e1a6e
-- title:
--   T: ext Trace chart indep
-- statement:
--   The T construction uses the ext Trace chart indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceChartIndepStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtTraceChartIndepStatement.lean#L11-L12

import Mathlib
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceChartIndep
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceChartIndepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.extTrace_chart_indep : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n} (T : HermSeq A 1 1) (a b : T.κ) (i : A.ι) {v : V n}, v ∈ chartSet T a i ∩ chartSet T b i → extTrace (midIn T a i) v = extTrace (midIn T b i) v := by sorry
