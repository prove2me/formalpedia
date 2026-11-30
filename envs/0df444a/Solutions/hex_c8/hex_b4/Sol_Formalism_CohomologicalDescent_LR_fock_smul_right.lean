-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.fock_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:39:36.225971+00:00
-- url     : https://prove2.me/submissions/e073a91a-e210-4d3b-b737-2031ab2b11e1

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Theorems.hex_3e.hex_ad.Thm_Formalism_CohomologicalDescent_LR_fock_smul_left
import Theorems.hex_bb.hex_35.Thm_Formalism_CohomologicalDescent_LR_fock_symm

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution {σ : Type} (c : ℚ) (f g : MvPolynomial σ ℚ) : fockQ f (c • g) = c * fockQ f g := by
  rw [fock_symm, fock_smul_left, fock_symm g]
end Formalism.CohomologicalDescent.LR
