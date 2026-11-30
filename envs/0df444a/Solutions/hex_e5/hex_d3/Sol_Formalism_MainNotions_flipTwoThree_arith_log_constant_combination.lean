-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.arith_log_constant_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:14:38.068155+00:00
-- url     : https://prove2.me/submissions/c9d22f99-0038-4bc7-8d41-3d1eb2e4eda8

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (C C1 Cd f m N N' Nm L lT lg : ℝ) (hf : 0 ≤ f) (hm : 1 ≤ m) (hN : 0 ≤ N) (hNN : N ≤ N')
    (hN' : 1 ≤ N') (hNm0 : 0 ≤ Nm) (hNm : Nm ≤ m * N') (hL : 0 ≤ L) (hT : 0 ≤ lT) (hg : 0 ≤ lg) :
    C1 * f * Nm ^ 2 * (L + lT + lg) + (C1 * f * Nm ^ 2 * (L + lT + lg) +
        (Cd * f * (m ^ 2 * N' + N * N') * (lT + lg) + C * f * m ^ 2 * N' ^ 2 * (L + lT + lg))) ≤
      (max C 0 + 2 * max C1 0 + 2 * |Cd|) * f * m ^ 2 * N' ^ 2 * (L + lT + lg) := by
  have hP0 : 0 ≤ L + lT + lg := by linarith
  obtain ⟨W, hWd⟩ : ∃ W, W = f * m ^ 2 * N' ^ 2 * (L + lT + lg) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hWd]; positivity
  have c1 : C1 * f * Nm ^ 2 * (L + lT + lg) ≤ max C1 0 * W := by
    have hsq : Nm ^ 2 ≤ m ^ 2 * N' ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hNm0 hNm 2
    calc C1 * f * Nm ^ 2 * (L + lT + lg) = C1 * (f * Nm ^ 2 * (L + lT + lg)) := by ring
      _ ≤ max C1 0 * (f * Nm ^ 2 * (L + lT + lg)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C1 0 * W := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          rw [hWd]
          calc f * Nm ^ 2 * (L + lT + lg) ≤ f * (m ^ 2 * N' ^ 2) * (L + lT + lg) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hf) hP0
            _ = _ := by ring
  have c5 : Cd * f * (m ^ 2 * N' + N * N') * (lT + lg) ≤ 2 * |Cd| * W := by
    have hm2 : 1 ≤ m ^ 2 := one_le_pow₀ hm
    have hN'0 : 0 ≤ N' := by linarith
    have hNsq : N' ≤ N' ^ 2 := by nlinarith
    have b1 : m ^ 2 * N' ≤ m ^ 2 * N' ^ 2 := mul_le_mul_of_nonneg_left hNsq (by positivity)
    have b2 : N * N' ≤ m ^ 2 * N' ^ 2 := by
      have h1 : N * N' ≤ N' ^ 2 := by nlinarith
      have h' : N' ^ 2 ≤ m ^ 2 * N' ^ 2 := le_mul_of_one_le_left (by positivity) hm2
      linarith
    calc Cd * f * (m ^ 2 * N' + N * N') * (lT + lg) = Cd * (f * (m ^ 2 * N' + N * N') * (lT + lg)) := by ring
      _ ≤ |Cd| * (f * (m ^ 2 * N' + N * N') * (lT + lg)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cd| * (f * (2 * (m ^ 2 * N' ^ 2)) * (L + lT + lg)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hf) (by linarith)
            (by positivity) (by positivity)
      _ = 2 * |Cd| * W := by rw [hWd]; ring
  have cC : C * f * m ^ 2 * N' ^ 2 * (L + lT + lg) ≤ max C 0 * W := by
    calc C * f * m ^ 2 * N' ^ 2 * (L + lT + lg) = C * W := by rw [hWd]; ring
      _ ≤ max C 0 * W := mul_le_mul_of_nonneg_right (le_max_left _ _) hW0
  have fin : (max C 0 + 2 * max C1 0 + 2 * |Cd|) * f * m ^ 2 * N' ^ 2 * (L + lT + lg) =
      max C 0 * W + 2 * (max C1 0 * W) + 2 * |Cd| * W := by rw [hWd]; ring
  rw [fin]
  linarith
end Formalism.MainNotions.flipTwoThree
