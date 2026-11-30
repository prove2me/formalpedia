-- Prove2me | solution 1 for GlobalTheory.T.covolumeQuotient_ofReal_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:46:14.078311+00:00
-- url     : https://prove2.me/submissions/a1c09e3f-4bde-4e61-b87e-d505f3560342

import Mathlib
import Definitions.hex_e5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeQuotientOfRealIdentity
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_8c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeQuotientOfRealIdentityStatement
import Theorems.hex_87.hex_70.Thm_GlobalTheory_covolQuotient_arith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d c : ℝ) (f t : ℕ) (m : ℝ≥0∞), 1 ≤ d → 0 < c → ENNReal.ofReal (((d ^ 2) ^ (2 * t))⁻¹ * (2⁻¹ : ℝ) ^ f * Real.sqrt (d ^ 2)) = ENNReal.ofReal ((d ^ (2 * t))⁻¹ * (2⁻¹ : ℝ) ^ 0 * Real.sqrt d) * m → ENNReal.ofReal ((2 * c) ^ f) * m = ENNReal.ofReal (d ^ (1 / 2 - 2 * (t : ℝ)) * c ^ f) := by
  first | exact @GlobalTheory.covolQuotient_arith | exact GlobalTheory.covolQuotient_arith | (intros; apply GlobalTheory.covolQuotient_arith <;> assumption)
end _root_.GlobalTheory.T
