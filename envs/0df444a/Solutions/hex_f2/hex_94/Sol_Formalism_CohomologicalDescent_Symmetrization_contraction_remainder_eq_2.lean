-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.contraction_remainder_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:07:46.516873+00:00
-- url     : https://prove2.me/submissions/5c09c49b-199f-4707-8e7f-4dcd87ceaae1

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1b.hex_e6.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_apply_cons
import Theorems.hex_5d.hex_21.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_apply_eval
import Theorems.hex_66.hex_40.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_apply_formula
import Theorems.hex_80.hex_12.Thm_Formalism_CohomologicalDescent_Symmetrization_unitFirst_apply_formula
import Theorems.hex_92.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_mixedCasimir_apply_sum
import Theorems.hex_a2.hex_67.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_swap_succ_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) :
    leviRemainder S n v0 z = contr k 0 v0 (S.w • z - Om k S.EW 0 z) - ∑ t : Fin n, flippedLetterTerm S n v0 z t -
      ∑ t : Fin n, contr k 0 v0 (permY k (Equiv.swap 0 t.succ) z) := by
  funext g
  have hX : ∀ β : P, (diagX k S.w v0.2 β (contr k 0 (v0.1, β) z)) g =
      (if v0.2 = β then S.w • z (Fin.cons (v0.1, β) g) else 0) -
        ∑ j, (if (g j).2 = β then z (Fin.cons (v0.1, β) (Function.update g j ((g j).1, v0.2))) else 0) := by
    intro β
    simp only [diagX, LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
      unitFirst_apply_formula, contract_zero_apply_cons]
    congr 1
    split_ifs
    · simp [contract_zero_apply_cons]
    · simp
  have hY : ∀ b : R, (diagY k S.EW b v0.1 (contr k 0 (b, v0.2) z)) g =
      S.EW b v0.1 (z (Fin.cons (b, v0.2) g)) +
        ∑ j, (if (g j).1 = b then z (Fin.cons (b, v0.2) (Function.update g j (v0.1, (g j).2))) else 0) := by
    intro b
    simp only [diagY, LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, Finset.sum_apply,
      unitSecond_apply_formula, contract_zero_apply_cons, onModule_apply_eval]
  simp only [leviRemainder, Pi.sub_apply, Finset.sum_apply, hX, hY, contract_zero_swap_succ_apply, flippedLetterTerm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, contract_zero_apply_cons, Pi.smul_apply,
    Pi.sub_apply, mixedCasimir_apply_sum, Fin.cons_zero, Fin.update_cons_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset P)), Finset.sum_comm (s := (Finset.univ : Finset R))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  abel
end Formalism.CohomologicalDescent.Symmetrization
