-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LA.lattice_z_rank_two_one_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T23:47:58.797777+00:00
-- url     : https://prove2.me/submissions/9dc93231-686d-4e88-85b8-10ef8d167637

import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_44.hex_f3.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PadicValIntProdElevenMultiples
import Definitions.hex_0e.hex_e2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_JointExactExponentStopHigh
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Theorems.hex_e4.hex_5c.Thm_Formalism_CohomologicalDescent_LA_la_eExp_r2n1
import Theorems.hex_89.hex_c2.Thm_Formalism_CohomologicalDescent_LA_sharp_rank_two_one_column

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LA
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LA
theorem _root_.solution : LemmaAZ_r2n1 := by
  unfold LemmaAZ_r2n1
  intro hn ν l hl
  rw [la_eExp_r2n1]
  exact (sharp_rank_two_one_column hn ν l _ hl).mpr le_rfl
end Formalism.CohomologicalDescent.LA
