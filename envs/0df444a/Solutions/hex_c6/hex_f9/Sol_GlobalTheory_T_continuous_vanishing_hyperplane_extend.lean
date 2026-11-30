-- Prove2me | solution 1 for GlobalTheory.T.continuous_vanishing_hyperplane_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:47:10.512494+00:00
-- url     : https://prove2.me/submissions/15d13617-3f98-4275-b724-940d2e36dd80

import Mathlib
import Definitions.hex_e2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtend
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_7c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtendStatement
import Theorems.hex_cd.hex_ef.Thm_GlobalTheory_vanish_on_hyperplane_of_vanish_off_others


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : ℕ} (b : A0 k) (L : Finset (A0 k)) (N : A0 k → ℂ), Continuous N → (∀ b' ∈ L, ∀ r : ℝ, b' ≠ r • b) →
  (∀ x, ⟪x, b⟫_ℝ = 0 → (∀ b' ∈ L, ⟪x, b'⟫_ℝ ≠ 0) → N x = 0) → ∀ x, ⟪x, b⟫_ℝ = 0 → N x = 0 := by
  first | exact @GlobalTheory.vanish_on_hyperplane_of_vanish_off_others | exact GlobalTheory.vanish_on_hyperplane_of_vanish_off_others | (intros; apply GlobalTheory.vanish_on_hyperplane_of_vanish_off_others <;> assumption)
end _root_.GlobalTheory.T
