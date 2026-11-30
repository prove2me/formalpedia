-- Prove2me | solution 1 for GlobalTheory.T.metric_ratio_periodic_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:01.238733+00:00
-- url     : https://prove2.me/submissions/f9edb675-74b7-423e-a0c4-d26d6ff18e26

import Mathlib
import Definitions.hex_ee.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricRatioPeriodicConstant
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_16.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricRatioPeriodicConstantStatement
import Theorems.hex_d0.hex_78.Thm_GlobalTheory_TateUniq_metric_eq_of_doubling


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (m h : Pt E g → ℝ) (φ : Pt E g → ℂ), (∀ P ∈ cov B g, 0 < m P) → (∀ P ∈ cov B g, 0 < h P) → (∀ l ∈ stdLat g, ∀ P ∈ cov B g, m (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ l P) * ‖j l P‖ ^ 2 = m P) → (∀ l ∈ stdLat g, ∀ P ∈ cov B g, h (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ l P) * ‖j l P‖ ^ 2 = h P) → (∀ b ∈ B, Continuous fun z => m (b, z)) → (∀ b ∈ B, Continuous fun z => h (b, z)) → (∀ P ∈ cov B g, m (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulN 2 P) = m P ^ 4 * ‖φ P‖ ^ 2) → (∀ P ∈ cov B g, h (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulN 2 P) = h P ^ 4 * ‖φ P‖ ^ 2) → Set.EqOn m h (cov B g) := by
  first | exact @GlobalTheory.TateUniq.metric_eq_of_doubling | exact GlobalTheory.TateUniq.metric_eq_of_doubling | (intros; apply GlobalTheory.TateUniq.metric_eq_of_doubling <;> assumption)
end _root_.GlobalTheory.T
