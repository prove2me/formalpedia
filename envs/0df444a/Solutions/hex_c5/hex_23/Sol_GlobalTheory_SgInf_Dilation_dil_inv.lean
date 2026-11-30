-- Prove2me | solution 1 for GlobalTheory.SgInf.Dilation.dil_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:30:29.419699+00:00
-- url     : https://prove2.me/submissions/aa26567f-1073-404d-998b-3fcb4c9759e0

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_b0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotent
import Theorems.hex_33.hex_eb.Thm_GlobalTheory_SgInf_Dilation_dil_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.Dilation
variable {k r : ℕ}
namespace GlobalTheory.SgInf.Dilation
theorem _root_.solution {τ : ℝ} (hτ : τ ≠ 0) : (dil k r τ)⁻¹ = dil k r τ⁻¹ := by
  exact Matrix.inv_eq_right_inv (dil_mul_inv hτ)
end GlobalTheory.SgInf.Dilation
