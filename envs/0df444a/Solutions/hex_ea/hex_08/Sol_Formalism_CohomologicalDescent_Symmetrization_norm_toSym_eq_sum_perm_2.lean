-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.norm_toSym_eq_sum_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:11:07.058644+00:00
-- url     : https://prove2.me/submissions/c352899f-bd30-4bd0-bda5-a59a2616e496

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_8a.hex_26.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_apply
import Theorems.hex_32.hex_43.Thm_Formalism_CohomologicalDescent_Symmetrization_content_comp_perm_eq
import Theorems.hex_1c.hex_5d.Thm_Formalism_CohomologicalDescent_Symmetrization_exists_perm_of_content_eq
import Theorems.hex_ab.hex_42.Thm_Formalism_CohomologicalDescent_Symmetrization_card_perms_matching_content_eq_mfact
import Theorems.hex_da.hex_82.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_apply_sum_fiber
import Theorems.hex_26.hex_8e.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_apply_eq_mfact_smul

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (z : Tens R P M n) : NmS k (toSym k z) = ∑ σ : Equiv.Perm (Fin n), perm k σ z := by
  funext g
  rw [norm_apply_eq_mfact_smul, toSym_apply_sum_fiber, Finset.sum_apply]
  simp only [permOnTensor_apply]
  rw [Finset.sum_comp z (fun σ : Equiv.Perm (Fin n) => g ∘ σ), Finset.smul_sum]
  have himg : (Finset.univ.image fun σ : Equiv.Perm (Fin n) => g ∘ σ) =
      Finset.univ.filter (fun g' : Fin n → R × P => cont g' = cont g) := by
    ext g'
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨σ, rfl⟩; exact content_comp_perm_eq g σ
    · intro h; exact exists_perm_of_content_eq g g' h.symm
  rw [himg]
  refine Finset.sum_congr rfl fun g' hg' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
  rw [card_perms_matching_content_eq_mfact g g' hg'.symm]
end Formalism.CohomologicalDescent.Symmetrization
