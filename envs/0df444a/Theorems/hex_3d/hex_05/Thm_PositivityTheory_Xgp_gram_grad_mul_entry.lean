-- Prove2me | Theorems.hex_3d.hex_05.Thm_PositivityTheory_Xgp_gram_grad_mul_entry
-- name    : PositivityTheory.Xgp.gram_grad.mul_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:22:11.994154+00:00
-- url     : https://prove2.me/theorems/3d05df58-6544-4ebd-803a-cc10f4bfa4bd
-- title:
--   gram grad: mul entry
-- statement:
--   The gram grad construction uses the mul entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XGramGrad.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XGramGrad.lean#L52-L59

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv
import Definitions.hex_04.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XGramGrad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.gram_grad

theorem PositivityTheory.Xgp.gram_grad.mul_entry {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (hα : 0 ≤ α) (hA : ∀ p q, ‖A p q‖ ≤ α) (hB : ∀ p q, ‖B p q‖ ≤ β) (p : Fin l) (q : Fin n) :
    ‖(A * B) p q‖ ≤ m * (α * β) := by sorry
