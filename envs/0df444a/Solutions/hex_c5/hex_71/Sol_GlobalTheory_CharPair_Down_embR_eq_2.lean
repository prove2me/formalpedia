-- Prove2me | solution 2 for GlobalTheory.CharPair.Down.embR_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:00:21.546544+00:00
-- url     : https://prove2.me/submissions/14f49a94-2892-4952-92c8-b7ddb8eb1b21

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_ce.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.Down
variable {P Q R : ℕ}
theorem solution (h : P ≤ R) (k : ℕ) (G : Mdl P Q) :
    embR P Q R h k G = aeval (fun ab : Fin P × Fin Q => mR P Q R ab.1 ab.2) G * detR P Q R h ^ k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
