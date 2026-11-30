-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.factorial_permExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:04:45.389677+00:00
-- url     : https://prove2.me/submissions/e7a33a19-0d6b-4277-bbad-24bcf755461a

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (σ : ι → Equiv.Perm (Fin N)) :
    ∏ x, ((permExp σ x).factorial : ℝ) = (superFact N : ℝ) ^ Fintype.card ι := by
  rw [Fintype.prod_prod_type, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have : ∏ i : Fin N, ((permExp σ (τ, i)).factorial : ℝ) = ∏ i : Fin N, ((N - 1 - (i : ℕ)).factorial : ℝ) :=
    Equiv.prod_comp (σ τ) fun i : Fin N => ((N - 1 - (i : ℕ)).factorial : ℝ)
  rw [this, Fin.prod_univ_eq_prod_range (fun i => ((N - 1 - i).factorial : ℝ)),
    Finset.prod_range_reflect (fun i => (i.factorial : ℝ)), superFact, Nat.cast_prod]
end GlobalTheory.FlagFormDeg
