-- Prove2me | solution 1 for GlobalTheory.FlagModulus.twoSided_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:10:08.289356+00:00
-- url     : https://prove2.me/submissions/1d2e94c1-7072-4b3f-bf18-a4f30100deb6

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
import Theorems.hex_13.hex_3d.Thm_GlobalTheory_FlagModulus_twoSided_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {n : ℕ}
namespace GlobalTheory.FlagModulus
theorem _root_.solution (f g X : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    twoSided f g X *ᵥ y = f *ᵥ (X *ᵥ (g *ᵥ y)) := by
  rw [twoSided_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end GlobalTheory.FlagModulus
