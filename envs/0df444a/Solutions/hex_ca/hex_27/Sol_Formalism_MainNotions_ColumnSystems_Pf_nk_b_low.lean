-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nk_b_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:45.824763+00:00
-- url     : https://prove2.me/submissions/b0b7819d-6ac3-4bac-b9c3-4d332a6ff960

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (r y : ℕ) (hr : 1 ≤ r) : (y : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)⁻¹ ≤ (sdXi r y : ℝ) := by
  unfold sdXi
  have h := Nat.pow_le_choose (α := ℝ) (r - 1) (y + r - 1)
  have e : y + r - 1 + 1 - (r - 1) = y + 1 := by omega
  rw [e, div_eq_mul_inv] at h
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
