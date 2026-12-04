-- Prove2me | solution 1 for GlobalTheory.DefLift.ColHigh.colLie_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:33:27.72398+00:00
-- url     : https://prove2.me/submissions/a2e57485-74a6-47d4-b3ed-d76e4bd15f1b

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_4d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegreeStatement
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_4f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnHighestWeightPolynomialMap
import Theorems.hex_bc.hex_93.Thm_GlobalTheory_DefLift_ColHigh_X_mul_pderiv_mem
import Theorems.hex_fd.hex_af.Thm_GlobalTheory_DefLift_colLie_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.DefLift
open GlobalTheory.DefLift.ColHigh
variable {ι : Type} {m n : ℕ}
namespace GlobalTheory.DefLift.ColHigh
theorem _root_.solution (d : ℕ) (t : ι) (k l : Fin n) (P : Pol ι m n)
    (hP : P ∈ restrictTotalDegree _ ℂ d) : colLie m t k l P ∈ restrictTotalDegree _ ℂ d := by
  rw [colLie_apply]
  exact Submodule.sum_mem _ fun i _ => X_mul_pderiv_mem d _ _ P hP
end GlobalTheory.DefLift.ColHigh
