-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.weight_content_swap_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:37:04.26094+00:00
-- url     : https://prove2.me/submissions/b64218a0-4f56-49ae-952d-f7d700e3e61e

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_f2.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_eq_sum_roots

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
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {n : ℕ} (g : Fin n → R × P) (σ : Equiv.Perm (Fin n)) :
    beta (cont (fun s => ((g (σ s)).1, (g s).2))) = beta (cont g) := by
  rw [weight_content_eq_sum_roots, weight_content_eq_sum_roots]
  unfold letterRoot
  simp only [Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp σ (fun s => (Pi.single (Sum.inr (g s).1) (1 : ℤ) : P ⊕ R → ℤ))
end Formalism.CohomologicalDescent.Symmetrization
