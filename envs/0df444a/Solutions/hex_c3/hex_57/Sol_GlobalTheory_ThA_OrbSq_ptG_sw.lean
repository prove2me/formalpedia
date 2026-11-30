-- Prove2me | solution 1 for GlobalTheory.ThA.OrbSq.ptG_sw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:07.604105+00:00
-- url     : https://prove2.me/submissions/fa195fff-d9cb-4f3e-8ab1-c208e0e53043

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Theorems.hex_78.hex_34.Thm_GlobalTheory_ThA_OrbSq_ptMat_sw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.OrbSq
namespace GlobalTheory.ThA.OrbSq
theorem _root_.solution {r : ℕ} (T T' : ℝ) (γ : Point ℂ (r + 1)) : D.ptG (T * T') r (sw γ.1) = ThB.Gpt T T' γ := by
  unfold D.ptG ThB.Gpt leadMinor
  rw [← ptMat_sw]
  rfl
end GlobalTheory.ThA.OrbSq
