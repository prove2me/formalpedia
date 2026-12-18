-- Prove2me | solution 1 for GlobalTheory.T.cone_ball_log_gap_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:28:28.869642+00:00
-- url     : https://prove2.me/submissions/a1efdb61-32ca-46de-a7f8-3f68503d7dd9

import Mathlib
import Definitions.hex_c9.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConeBallLogGapIntegral
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_ed.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConeBallLogGapIntegralStatement
import Theorems.hex_5b.hex_0e.Thm_GlobalTheory_CompanionTheory_Relay_cone_ball_log_gap_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n e : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
  (f : MvPolynomial (Fin (e + 1) × Fin n) ℂ) (u : Fin n → ℂ),
  IsProjPrime W → IsChowForm W (e + 1) f → linForm u ∉ W →
    ∫⁻ y in coneBall h W, logGap h u y ∂(Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) < ⊤ ∧
      (∫⁻ y in coneBall h W, logGap h u y ∂(Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ))).toReal =
        Real.log (h.norm u) * ((Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) (coneBall h W)).toReal -
          ∫ y in coneBall h W, fsLog h u (h.pointOf y) ∂(Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) := by
  first | exact @GlobalTheory.CompanionTheory.Relay.cone_ball_log_gap_integral | exact GlobalTheory.CompanionTheory.Relay.cone_ball_log_gap_integral | (intros; apply GlobalTheory.CompanionTheory.Relay.cone_ball_log_gap_integral <;> assumption)
end _root_.GlobalTheory.T
