-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.commute_partial_jucysMurphy_sums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:52.760266+00:00
-- url     : https://prove2.me/submissions/4810d8e9-01e7-43e7-b962-0e8e3b6a6654

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_a2.hex_be.Thm_Formalism_CohomologicalDescent_Symmetrization_transposition_commute_disjoint_pair
import Theorems.hex_6b.hex_7f.Thm_Formalism_CohomologicalDescent_Symmetrization_transposition_commute_sum_shared
import Theorems.hex_b1.hex_a9.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_sum_of_commute_pair_and_rest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {A R : Type*} [Ring A] [Fintype R] [DecidableEq R]
variable (ε : ℕ → R → R → A) (H1 : ∀ j, GlRel (ε j))
  (H2 : ∀ i j, i ≠ j → ∀ a b c d, Commute (ε i a b) (ε j c d))
include H1 H2
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (i j : ℕ) (hij : i < j) :
    Commute (∑ a ∈ Finset.range i, positionTransposition ε a i) (∑ a ∈ Finset.range j, positionTransposition ε a j) := by
  refine Commute.sum_left _ _ _ fun a ha => ?_
  have hai : a < i := Finset.mem_range.1 ha
  refine commute_sum_of_commute_pair_and_rest _ (fun b => positionTransposition ε b j) _ a i (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 hij)
    (by omega) (transposition_commute_sum_shared ε H1 H2 a i j (by omega) (by omega) (by omega)) ?_
  intro b hb hba hbi
  have hbj : b < j := Finset.mem_range.1 hb
  exact transposition_commute_disjoint_pair ε H2 a i b j hba hbi (by omega) (by omega)
end Formalism.CohomologicalDescent.Symmetrization
