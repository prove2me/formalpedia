-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lpc_Dpart_glrel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:46:55.549156+00:00
-- url     : https://prove2.me/submissions/93a6fe57-017d-4b5e-8786-df0fb250e8e3

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Theorems.hex_cb.hex_02.Thm_Formalism_CohomologicalDescent_LP_lpc_glrel_add
import Theorems.hex_93.hex_31.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_zero
import Theorems.hex_42.hex_d2.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_succ
import Theorems.hex_f8.hex_36.Thm_Formalism_CohomologicalDescent_LP_lpc_eps_glrel
import Theorems.hex_0a.hex_72.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_comm_eps
import Theorems.hex_80.hex_38.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_gl_relations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable (K : Type*) {R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] {n : ℕ}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution {EM : R → R → Module.End K M} (h : GlRel EM) (j : ℕ) :
    GlRel (Dpart K EM j : R → R → Module.End K (Tens R P M n)) := by
  induction j with
  | zero =>
    have e : (Dpart K EM 0 : R → R → Module.End K (Tens R P M n)) = fun a b => onM K (EM a b) := by
      funext a b
      exact lpc_Dpart_zero K EM a b
    rw [e]
    exact onModule_gl_relations K h
  | succ j ih =>
    have e : (Dpart K EM (j + 1) : R → R → Module.End K (Tens R P M n)) =
        fun a b => Dpart K EM j a b + epsY K n j a b := by
      funext a b
      exact lpc_Dpart_succ K EM j a b
    rw [e]
    exact lpc_glrel_add _ _ ih (lpc_eps_glrel K j) (fun a b c d => lpc_Dpart_comm_eps K EM j j le_rfl a b c d)
end Formalism.CohomologicalDescent.LP
