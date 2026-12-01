-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_zero_tailRemainder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:23:24.398862+00:00
-- url     : https://prove2.me/submissions/fa2af288-e707-4b27-a80a-c2e8d5bf87e7

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_a6.hex_ba.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_contract_succ_comm
import Theorems.hex_b9.hex_f0.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_positionCasimir_succ
import Theorems.hex_a1.hex_28.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_permSecond_swap_succ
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

theorem solution (m : ℕ) (v v0 : R × P) (z : Tens R P S.W (m + 2)) :
    contr k 0 v (tailRemainder S (m + 1) v0 z) = raisingRemainder S m v0 (contr k 0 v z) := by
  simp only [tailRemainder, raisingRemainder, map_sub, map_sum, map_add,
    contract_zero_contract_succ_comm, map_smul, contract_zero_positionCasimir_succ,
    contract_zero_permSecond_swap_succ]

