-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symMap_succ_eq_sum_contract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:56.832547+00:00
-- url     : https://prove2.me/submissions/f59801ec-5db4-41bc-9d85-109790db0fc4

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_8a.hex_6e.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_apply_insertNth
import Theorems.hex_18.hex_b4.Thm_Formalism_CohomologicalDescent_Symmetrization_wordProduct_insertNth
import Theorems.hex_ad.hex_15.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_apply_sum_words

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
  (S : HidaSetting k V P R)
variable [Fintype P] [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (n : ℕ) (j : Fin (n + 1)) (z : Tens R P S.W (n + 1)) :
    S.mu (n + 1) z = ∑ v, S.f v (S.mu n (contr k j v z)) := by
  simp only [symMap_apply_sum_words, map_sum, contract_apply_insertNth]
  rw [← (Fin.insertNthEquiv (fun _ => R × P) j).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun g _ => ?_
  have h : (Fin.insertNthEquiv (fun _ => R × P) j) (v, g) = j.insertNth v g := rfl
  rw [h, wordProduct_insertNth]
  rfl
end Formalism.CohomologicalDescent.Symmetrization
