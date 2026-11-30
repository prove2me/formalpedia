-- Prove2me | solution 1 for GlobalTheory.T.flow_programme_bounds_and_low_level_optimum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:57:48.612724+00:00
-- url     : https://prove2.me/submissions/d8282c5d-aff4-4333-afbe-da28712163d1

import Mathlib
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimum
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Theorems.hex_62.hex_25.Thm_GlobalTheory_BasicFlow_main
import Theorems.hex_6c.hex_b6.Thm_GlobalTheory_FlowProgrammeFacts_main
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_FlowProgramme_main
import Theorems.hex_c2.hex_e4.Thm_GlobalTheory_FlowScaling_main
import Theorems.hex_fe.hex_bf.Thm_GlobalTheory_LevelsOrbits_main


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
theorem _root_.solution : ∀ (l d : ℕ) [NeZero d] (D : ZMod d → ℝ), 2 ≤ l → (∀ a, 0 ≤ D a) →
  rho l * ∑ a, D a ≤ Fnum l d D ∧ (∀ t : ℝ, 0 ≤ t → Fnum l d (fun a => t * D a) = t * Fnum l d D) ∧ Formalism.BasicNotions.lpF l d D = Fnum l d D ∧
  ∀ i₀ : ℕ, ∃ x : ZMod d → ℕ → ℝ, IsFlow l d D x ∧ (∀ a i, i₀ ≤ i → x a i = 0) ∧ gam l * ∑ a, D a - flowVal d x ≤ Fnum l d D + ((l : ℝ) ^ i₀)⁻¹ * ∑ a, D a := by
  first | exact @GlobalTheory.FlowProgrammeFacts.main | exact GlobalTheory.FlowProgrammeFacts.main | (intros; apply GlobalTheory.FlowProgrammeFacts.main <;> assumption)
end _root_.GlobalTheory.T
