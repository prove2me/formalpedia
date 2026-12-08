-- Prove2me | Theorems.hex_3f.hex_99.Thm_GlobalTheory_AutGrowth_contDiffOn_smoothing_integrand
-- name    : GlobalTheory.AutGrowth.contDiffOn_smoothing_integrand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:08:11.936406+00:00
-- url     : https://prove2.me/theorems/3f99e91b-325d-58fd-9aa1-ecf9386c286b
-- title:
--   Aut Growth: cont Diff On smoothing integrand
-- statement:
--   The Aut Growth construction uses the cont Diff On smoothing integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLieSmoothingMemSmoothAdelicFunctions.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLieSmoothingMemSmoothAdelicFunctions.lean#L24-L43

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology Set
open scoped ContDiff
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.AutGrowth.contDiffOn_smoothing_integrand {α : Lie E a → ℂ} (hα : IsTest (invSet E a) α) {ψ : GA E a → ℂ}
    (hψ : ψ ∈ Sm E a) (g : GA E a) :
    ContDiffOn ℝ ∞ (fun q : Lie E a × Lie E a => α (-q.2) * chart ψ g (lmul q.1 (-q.2))) (invSet E a ×ˢ univ) := by sorry
