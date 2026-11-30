-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lpc_Dpart_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:51.24406+00:00
-- url     : https://prove2.me/submissions/ac45613b-1dd7-46e0-9b61-638d7ee84c4c

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Theorems.hex_4c.hex_ce.Thm_Formalism_CohomologicalDescent_LP_lpc_unitY_diag
import Theorems.hex_f9.hex_49.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable (K : Type*) {R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] {n : ℕ}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (EM : R → R → Module.End K M) (j : ℕ) (a : R) (z : Tens R P M n) (g : Fin n → R × P) :
    Dpart K EM j a a z g = EM a a (z g) + (lpc_cnt j a g : K) • z g := by
  unfold Dpart
  rw [LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, Finset.sum_apply, onModule_apply]
  congr 1
  simp only [lpc_unitY_diag]
  rw [← Finset.sum_filter, Finset.sum_const, lpc_cnt, Nat.cast_smul_eq_nsmul]
end Formalism.CohomologicalDescent.LP
