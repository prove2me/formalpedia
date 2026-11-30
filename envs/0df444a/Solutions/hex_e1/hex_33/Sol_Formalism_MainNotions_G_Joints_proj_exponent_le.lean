-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.proj_exponent_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:33:42.644891+00:00
-- url     : https://prove2.me/submissions/be191b18-0453-452c-b261-2fbe73afa176

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (p r dS : ℕ) :
    ((N0 r * Nat.log p (2 * dS + r - 1) : ℕ) : ℝ) ≤ ((r.choose 2 : ℕ) : ℝ) * Real.logb p (2 * (dS : ℝ) + r) := by
  have h1 : N0 r = r.choose 2 := by rw [Nat.choose_two_right]; rfl
  have h2 : (Nat.log p (2 * dS + r - 1) : ℝ) ≤ Real.logb p (2 * (dS : ℝ) + r) := by
    have a1 : Nat.log p (2 * dS + r - 1) ≤ Nat.log p (2 * dS + r) := Nat.log_mono_right (Nat.sub_le _ _)
    have a2 := Real.natLog_le_logb (2 * dS + r) p
    have a3 : ((2 * dS + r : ℕ) : ℝ) = 2 * (dS : ℝ) + r := by push_cast; ring
    rw [a3] at a2
    exact le_trans (by exact_mod_cast a1) a2
  rw [h1, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
end Formalism.MainNotions.G.Joints
