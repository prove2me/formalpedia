-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_step_zero_of_bounded_cd2f401420eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:15.895998+00:00
-- url     : https://prove2.me/submissions/a13c89b2-79a5-4460-b527-7ad8c89985fc

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_d9.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PThirdDifferenceConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
namespace GroundTheory.Heights₂.Heights
namespace ThirdDifferenceConstant
theorem _root_.solution (u v K : ℝ)
    (h : ∀ n : ℕ, |u + n * v| ≤ K) : v = 0 := by
  by_contra hv
  have hv' : 0 < |v| := abs_pos.mpr hv
  obtain ⟨n, hn⟩ := exists_nat_gt ((K + |u|) / |v|)
  have h1 : |(n : ℝ) * v| ≤ K + |u| := by
    have : (n : ℝ) * v = (u + n * v) - u := by ring
    rw [this]
    linarith [abs_sub (u + n * v) u, h n]
  rw [abs_mul, Nat.abs_cast] at h1
  rw [div_lt_iff₀ hv'] at hn
  linarith
end ThirdDifferenceConstant
end GroundTheory.Heights₂.Heights
