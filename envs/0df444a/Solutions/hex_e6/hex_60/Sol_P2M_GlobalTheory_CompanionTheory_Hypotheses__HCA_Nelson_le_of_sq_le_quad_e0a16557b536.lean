-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_le_of_sq_le_quad_e0a16557b536
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:07:00.647497+00:00
-- url     : https://prove2.me/submissions/de9c9bf3-d5f2-4bfb-9cbc-dfe583a6aa1b

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
theorem _root_.solution (A B s E : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hs0 : 0 ≤ s) (hE0 : 0 ≤ E)
    (h : B ^ 2 ≤ s ^ 2 * A ^ 2 + E * A * B) : B ≤ (s + E) * A := by
  by_contra hc
  rw [not_le] at hc
  have hsA : s * A ≤ B := by nlinarith [mul_nonneg hE0 hA0]
  have hB : 0 < B := lt_of_le_of_lt (mul_nonneg (add_nonneg hs0 hE0) hA0) hc
  have h1 : (s + E) * A * B < B * B := mul_lt_mul_of_pos_right hc hB
  have h2 : s * A * (s * A) ≤ s * A * B := mul_le_mul_of_nonneg_left hsA (mul_nonneg hs0 hA0)
  nlinarith [h1, h2, h]
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
