-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.raising_symMap_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:02.137042+00:00
-- url     : https://prove2.me/submissions/f19a294c-0269-4eb9-bbe6-08e3511e5616

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_97.hex_ca.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_lowering_commutator
import Theorems.hex_c2.hex_6f.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_succ_eq_sum_contract
import Theorems.hex_bc.hex_c6.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_diagSecond_intertwines
import Theorems.hex_fb.hex_5c.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_diagFirst_intertwines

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
    S.e v0 (S.mu (n + 1) z) =
      ∑ v, S.f v (S.e v0 (S.mu n (contr k 0 v z))) + S.mu n (leviRemainder S n v0 z) := by
  rw [symMap_succ_eq_sum_contract S n 0 z, map_sum]
  simp_rw [raising_lowering_commutator, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  unfold leviRemainder
  rw [map_sub, map_sum, map_sum]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [symMap_diagFirst_intertwines]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [symMap_diagSecond_intertwines]
end Formalism.CohomologicalDescent.Symmetrization
