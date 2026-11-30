-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.initial_level_mono_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:37:00.367698+00:00
-- url     : https://prove2.me/submissions/8662004a-8a42-4ac1-81e7-2f08a662266c

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
import Definitions.hex_e6.hex_ec.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleZpowMono
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_87.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_InitialLevelMonoWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {C Ct0 Ct0' : ℝ} (hC : 0 ≤ C) (h : Ct0 ≤ Ct0') (p N N₁ L₁ G' k : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    t0 C Ct0 p N N₁ L₁ G' k a ≤ t0 C Ct0' p N N₁ L₁ G' k a := by
  unfold t0 tableLineDegreeFive.La
  have hl : 0 ≤ Real.log a := Real.log_nonneg ha
  have ha0 : 0 ≤ a := by linarith
  have hB : 0 ≤ C * (N₁ : ℝ) ^ 2 * Real.log a * a / (p * k) + a * (p : ℝ) ^ (-(L₁ : ℤ)) + k * (p : ℝ) ^ G' := by
    positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hN) hB
end Formalism.MainNotions.Pf14
