-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.contract_last_jucysMurphy_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:19:59.815286+00:00
-- url     : https://prove2.me/submissions/d42a25d0-03d3-4eab-aa1d-1f148162fe12

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_3c.hex_be.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_last_apply_snoc
import Theorems.hex_b4.hex_1d.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_apply
import Theorems.hex_87.hex_53.Thm_Formalism_CohomologicalDescent_Symmetrization_filter_lt_castSucc_eq_map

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
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (EM : R → R → Module.End k M) (j : Fin n) (v : R × P) (z : Tens R P M (n + 1)) :
    contr k (Fin.last n) v (xJM k EM j.castSucc z) = xJM k EM j (contr k (Fin.last n) v z) := by
  funext g
  rw [contract_last_apply_snoc, jucysMurphy_apply, jucysMurphy_apply, filter_lt_castSucc_eq_map, Finset.sum_map]
  congr 1
  · refine Finset.sum_congr rfl fun b' _ => ?_
    rw [contract_last_apply_snoc, Fin.snoc_castSucc, Fin.snoc_update]
  · refine Finset.sum_congr rfl fun j' _ => ?_
    rw [contract_last_apply_snoc]
    congr 1
    funext s
    refine Fin.lastCases ?_ (fun t => ?_) s
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · simp
      · exact (Fin.castSucc_lt_last j').ne'
      · exact (Fin.castSucc_lt_last j).ne'
    · have : Equiv.swap (Fin.castSuccEmb j') j.castSucc t.castSucc = (Equiv.swap j' j t).castSucc :=
        ((Fin.castSucc_injective n).map_swap j' j t).symm
      rw [this]
      simp
end Formalism.CohomologicalDescent.Symmetrization
