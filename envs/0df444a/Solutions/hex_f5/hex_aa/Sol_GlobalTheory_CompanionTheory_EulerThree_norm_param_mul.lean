-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.norm_param_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:24:40.043039+00:00
-- url     : https://prove2.me/submissions/3f376fa9-4cea-4a54-aa6f-9d883b3d429c

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {a : ℂ} (ha : ‖a‖ = 1) (s : ℂ) :
    ‖a * (p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  rw [norm_mul, ha, one_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
  simp
end GlobalTheory.CompanionTheory.EulerThree
