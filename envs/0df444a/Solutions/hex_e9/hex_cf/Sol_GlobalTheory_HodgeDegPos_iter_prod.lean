-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.iter_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:20:13.686957+00:00
-- url     : https://prove2.me/submissions/6448f587-4df1-4e75-b79c-4045d911ba8e

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_5c.hex_96.Thm_GlobalTheory_HodgeDegPos_iter_mul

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
theorem _root_.solution {κ : Type} (T : Finset κ) (l : κ → A) (W : A) (c : ℝ) (hW : D W = 0)
    (hl : ∀ p ∈ T, D (l p) = algebraMap ℝ A c) :
    D^[T.card] ((∏ p ∈ T, l p) * W) = ((T.card.factorial : ℝ) * c ^ T.card) • W := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun p hp => hl p (Finset.mem_insert_of_mem hp)
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, mul_assoc,
      iter_mul D _ _ c (hl a (Finset.mem_insert_self _ _)), Function.iterate_succ_apply', ih',
      Derivation.map_smul, hW, smul_zero, mul_zero, zero_add, smul_smul, Nat.factorial_succ]
    congr 1
    push_cast
    ring
end GlobalTheory.HodgeDegPos
