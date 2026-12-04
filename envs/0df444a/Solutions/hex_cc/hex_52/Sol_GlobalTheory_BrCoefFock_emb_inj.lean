-- Prove2me | solution 1 for GlobalTheory.BrCoefFock.emb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:29.194863+00:00
-- url     : https://prove2.me/submissions/651883d3-b718-4506-a85d-7096ff79266d

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCoefFock
variable {K : Type} [Field K] {n : ℕ}
namespace GlobalTheory.BrCoefFock
theorem _root_.solution : Function.Injective (fun v : Fin n × Fin n => ((v.1.castSucc, v.2) : Fin (n + 1) × Fin n)) :=
  (Fin.castSucc_injective n).prodMap Function.injective_id
end GlobalTheory.BrCoefFock
