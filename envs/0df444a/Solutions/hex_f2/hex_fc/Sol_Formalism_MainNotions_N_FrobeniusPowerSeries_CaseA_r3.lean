-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA.r3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:46:12.540902+00:00
-- url     : https://prove2.me/submissions/a8d049b9-9c52-4356-958b-329e9f1b45e0

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA
theorem _root_.solution {x H : ℝ} (hx : 11 ≤ x) (hH : 0 ≤ H) :
    H * (2 * x - 1) / (x - 1) ^ 2 * (x - 1)⁻¹ ≤ 77 / 30 * H * x⁻¹ ^ 2 := by
  have hx1 : 0 < x - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hy : 0 ≤ x - 11 := by linarith
  have key : (2 * x - 1) / (x - 1) ^ 3 ≤ 77 / 30 * x⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hy hy) hy, mul_nonneg hy hy]
  calc H * (2 * x - 1) / (x - 1) ^ 2 * (x - 1)⁻¹ = H * ((2 * x - 1) / (x - 1) ^ 3) := by
        field_simp
    _ ≤ H * (77 / 30 * x⁻¹ ^ 2) := mul_le_mul_of_nonneg_left key hH
    _ = 77 / 30 * H * x⁻¹ ^ 2 := by ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA
