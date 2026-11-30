-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_last_perm_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:04:19.86416+00:00
-- url     : https://prove2.me/submissions/ae13361f-84b7-4878-a0bf-17f68a46d70c

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_8a.hex_26.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_apply
import Theorems.hex_3c.hex_be.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_last_apply_snoc
import Theorems.hex_0f.hex_3e.Thm_Formalism_CohomologicalDescent_Symmetrization_snoc_comp_eq_comp_permExtendLast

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ} (v : R × P)
    (X : Tens R P M (n + 1)) (hX : ∀ σ, perm k σ X = X) (σ : Equiv.Perm (Fin n)) :
    perm k σ (contr k (Fin.last n) v X) = contr k (Fin.last n) v X := by
  funext g
  rw [permOnTensor_apply, contract_last_apply_snoc, contract_last_apply_snoc, snoc_comp_eq_comp_permExtendLast]
  exact congrFun (hX (permExtendLast σ)) (Fin.snoc g v)
end Formalism.CohomologicalDescent.Symmetrization
