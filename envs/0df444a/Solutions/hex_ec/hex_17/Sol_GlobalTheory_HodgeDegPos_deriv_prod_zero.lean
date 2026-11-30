-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.deriv_prod_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:18.675885+00:00
-- url     : https://prove2.me/submissions/62ac7ba9-4d86-4a7c-b508-c3b7e7be9891

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {A : Type} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A)
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution {κ : Type} (T : Finset κ) (l : κ → A) (hl : ∀ p ∈ T, D (l p) = 0) :
    D (∏ p ∈ T, l p) = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih fun p hp => hl p (Finset.mem_insert_of_mem hp),
      hl a (Finset.mem_insert_self _ _)]
    simp
end GlobalTheory.HodgeDegPos
