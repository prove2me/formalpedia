-- Prove2me | Theorems.hex_3b.hex_ed.Thm_GlobalTheory_T_euler_contraction_chart_forms
-- name    : GlobalTheory.T.euler_contraction_chart_forms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:06:22.876116+00:00
-- url     : https://prove2.me/theorems/3bedfa97-662b-54c0-9df0-aa8d5aceb684
-- title:
--   T: euler contraction chart forms
-- statement:
--   The T construction uses the euler contraction chart forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/EulerContractionChartForms.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/EulerContractionChartForms.lean#L6-L7

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_55.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerContractionChartForms
import Definitions.hex_7f.hex_d7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EulerContractionChartForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR

theorem GlobalTheory.T.euler_contraction_chart_forms : ∀ (K : Type) [Field K] (A : Subring K) (n : ℕ) (x : Fin n → Kˣ) (J : Finset (Fin n)) (t : Kˣ) (i : Fin n) (θ : abelian₂ K →ₗ[K] abelian₂ K), (∀ j, (x j : K) ∈ A) → IsEulerContraction x i θ → (∀ q, ∀ η ∈ chartForms A x J t (q + 1), θ η ∈ chartForms A x J t q) ∧ ∀ η ∈ chartForms A x J t 0, θ η = 0 := by sorry
