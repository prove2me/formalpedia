-- Prove2me | solution 1 for GlobalTheory.T.covolume_numerical_bounds_collect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:24:25.008115+00:00
-- url     : https://prove2.me/submissions/04ce7c4c-555d-4caf-8227-5eaddcce1b3f

import Mathlib
import Definitions.hex_ca.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNumericalBoundsCollect
import Definitions.hex_d3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNumericalBoundsCollectStatement
import Theorems.hex_6e.hex_3a.Thm_GlobalTheory_covol_numerical_collect


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (CG CB f r Lb S N0 sz c₁ q ℓ lb dd : ℝ), 0 ≤ CG → 0 ≤ CB → 1 ≤ f → 1 ≤ r → 1 ≤ Lb → 0 ≤ S → 0 ≤ q → q ≤ r → 0 ≤ ℓ → ℓ ≤ 3 * Lb → |c₁| ≤ 9 * r * Lb → 0 ≤ N0 → N0 ≤ S + f * (4 * (f * r + 1) + 1) → 0 ≤ sz → sz ≤ (1 + r) * S + r * f * (4 * (f * r + 1) + 1) → lb ≤ CB * (f * r * Lb) ^ 2 → dd ≤ 391 / 2 * (f * r * Lb) ^ 2 → (f * r + 1) * (2 * (f * r) * Real.log (2 * Real.pi)) + ((|c₁| + q * ℓ) * N0 + lb + dd + 1) + CG * (f * r * Lb) ^ 2 * sz ≤ (11 * CG + CB + 500) * ((f * r * Lb) ^ 3 * S + (f * r * Lb) ^ 5) := by
  first | exact @GlobalTheory.covol_numerical_collect | exact GlobalTheory.covol_numerical_collect | (intros; apply GlobalTheory.covol_numerical_collect <;> assumption)
end _root_.GlobalTheory.T
