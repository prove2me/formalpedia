-- Prove2me | solution 1 for GlobalTheory.T.haar_measure_local_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:39.911036+00:00
-- url     : https://prove2.me/submissions/238cdb29-ba06-4c93-a02e-8ede0ada34ee

import Mathlib
import Definitions.hex_64.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBall
import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_ca.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBallStatement
import Theorems.hex_91.hex_66.Thm_GlobalTheory_CompanionTheory_Equi_BallVol_measure_translate_ballV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)), IsStdV v lam → ∀ (k : ℕ) (a : Fv F v), lam ((fun z => z - a) ⁻¹' ballV v k) = ENNReal.ofReal (((Ideal.absNorm v.asIdeal : ℝ) ^ k)⁻¹) := by
  first | exact @GlobalTheory.CompanionTheory.Equi.BallVol.measure_translate_ballV | exact GlobalTheory.CompanionTheory.Equi.BallVol.measure_translate_ballV | (intros; apply GlobalTheory.CompanionTheory.Equi.BallVol.measure_translate_ballV <;> assumption)
end _root_.GlobalTheory.T
