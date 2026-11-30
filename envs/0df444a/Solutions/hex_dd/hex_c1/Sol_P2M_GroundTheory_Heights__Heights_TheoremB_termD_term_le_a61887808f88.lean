-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_termD_term_le_a61887808f88
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:41:38.97426+00:00
-- url     : https://prove2.me/submissions/ba20f18e-5783-4fb1-8ce5-9de76ae222f0

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_9d.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTermD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) ≤ 2 * (Real.log p / p) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hden : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hp0 : (0 : ℝ) < p := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ hden hp0]
  nlinarith [mul_nonneg hlog (by nlinarith : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 2)]
end GroundTheory.Heights₂.Heights.TheoremB
