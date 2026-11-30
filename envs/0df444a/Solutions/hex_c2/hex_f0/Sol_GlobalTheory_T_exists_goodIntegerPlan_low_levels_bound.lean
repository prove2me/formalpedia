-- Prove2me | solution 1 for GlobalTheory.T.exists_goodIntegerPlan_low_levels_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:49:45.966951+00:00
-- url     : https://prove2.me/submissions/58eb0818-8ef4-44bd-a050-df080ef9c2c2

import Mathlib
import Definitions.hex_45.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBound
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Theorems.hex_37.hex_15.Thm_GlobalTheory_GoodPlan_exists_plan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l d : ℕ) [NeZero d], 5 ≤ l → ∀ (n m k S : ℕ), 1 ≤ n → 1 ≤ k → ∀ (W : ZMod d → ℕ) (Ws : ZMod d → ℝ) (Good : ZMod d → ℕ → Set ℕ),
  (∀ a, 0 ≤ Ws a ∧ Ws a ≤ W a) → (∀ a, ∀ i ∈ oddLevels d, i < i0 k l → Windows S (Good a i)) →
  ∃ p : Plan l d W, (∀ a i, i0 k l ≤ i → p.y a i = 0) ∧ (∀ a i, p.y a i ≠ 0 → p.y a i ∈ Good a i) ∧
    p.bound n m ≤ Fnum l d (fun a => (n : ℝ) * Ws a) + thl k l * n * (∑ a, Ws a) + n * gam l * (∑ a, ((W a : ℝ) - Ws a)) +
      m * (∑ a, (W a : ℝ)) / ((l : ℝ) - 1) + 2 * (i0 k l : ℝ) * m * (∑ a, Ws a) / ((l : ℝ) - 1) + d * (i0 k l : ℝ) * (n * ((S : ℝ) + Real.logb l n + 1)) := by
  first | exact @GlobalTheory.GoodPlan.exists_plan | exact GlobalTheory.GoodPlan.exists_plan | (intros; apply GlobalTheory.GoodPlan.exists_plan <;> assumption)
end _root_.GlobalTheory.T
