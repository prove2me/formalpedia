-- Prove2me | solution 1 for GlobalTheory.AltCoeffPow.detE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:52.002827+00:00
-- url     : https://prove2.me/submissions/5a792c5c-a76c-4dae-a37a-685e8492f746

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow
namespace GlobalTheory.AltCoeffPow
theorem _root_.solution {N : ℕ} (n : Fin N → ℕ) :
    detE n = ∑ σ : Equiv.Perm (Fin N), monomial (Finsupp.equivFunOnFinite.symm fun j => n (σ j))
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, ((n (σ j)).factorial : ℝ)⁻¹) := by
  rw [detE, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib, map_mul, map_prod,
    map_intCast, Finsupp.coe_equivFunOnFinite_symm, mul_assoc]
end GlobalTheory.AltCoeffPow
