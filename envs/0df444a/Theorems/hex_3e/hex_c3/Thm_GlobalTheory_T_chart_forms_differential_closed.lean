-- Prove2me | Theorems.hex_3e.hex_c3.Thm_GlobalTheory_T_chart_forms_differential_closed
-- name    : GlobalTheory.T.chart_forms_differential_closed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:35:35.198296+00:00
-- url     : https://prove2.me/theorems/3ec3228f-d7cc-543d-9ce1-bbae9a07dd18
-- title:
--   T: chart forms differential closed
-- statement:
--   The T construction uses the chart forms differential closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ChartFormsDifferentialClosed.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ChartFormsDifferentialClosed.lean#L6-L7

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_be.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFormsDifferentialClosed
import Definitions.hex_fb.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ChartFormsDifferentialClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR

theorem GlobalTheory.T.chart_forms_differential_closed : ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (A : Subring K) (n : ℕ) (x : Fin n → Kˣ) (J : Finset (Fin n)) (t : Kˣ) (r : Fin n → ℕ), AlgChart A x → ∀ q, ∀ η ∈ chartForms A x J (t ^ p * ∏ j ∈ J, x j ^ r j) q, extD K η ∈ chartForms A x J (t ^ p * ∏ j ∈ J, x j ^ r j) (q + 1) := by sorry
