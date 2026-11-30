-- Prove2me | solution 1 for GlobalTheory.HTCPoly.eval_mul_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:17.961878+00:00
-- url     : https://prove2.me/submissions/f8f66e89-b248-44ba-a67f-51ed8a039a70

import Mathlib
import Definitions.hex_4d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateWeightGradedStatement
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishAtHodgeTateCocharacter
import Theorems.hex_bf.hex_f2.Thm_GlobalTheory_HTCPoly_unit_prod
import Theorems.hex_e2.hex_6c.Thm_GlobalTheory_HTCPoly_eval_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.HTCPoly
variable {C n : Type} [Field C] [Fintype n] [DecidableEq n]
namespace GlobalTheory.HTCPoly
theorem _root_.solution (k : n → ℤ) (u : Cˣ) (y : Matrix n n C) (p : MvPolynomial (n × n) C)
    (s : Finset ((n × n) →₀ ℕ)) (hs : p.support ⊆ s) :
    eval (fun ij => (y * Matrix.diagonal (fun j => ((u ^ k j : Cˣ) : C))) ij.1 ij.2) p
      = ∑ m ∈ s, ((u ^ wt k m : Cˣ) : C) * coeff m p * ∏ i : n × n, y i.1 i.2 ^ m i := by
  rw [eval_eq_sum _ _ s hs]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [Matrix.mul_diagonal, mul_pow, Finset.prod_mul_distrib, unit_prod]
  ring
end GlobalTheory.HTCPoly
