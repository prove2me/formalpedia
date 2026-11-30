-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegreeBasis.degBasis_of_degBasisG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:57:06.545709+00:00
-- url     : https://prove2.me/submissions/d38247f1-4b87-4252-b52c-255c8d5b48b1

import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d6.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegBasisOfDegBasisG
import Theorems.hex_ee.hex_03.Thm_PositivityTheory_Rg_BcB_D1_degG_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegreeBasis
namespace GlobalTheory.CompanionTheory.DegreeBasis
theorem _root_.solution : DegBasisG → DegBasis := by
  intro h E _ _ _ n k x M hM
  rw [← degG_eq x M]
  exact h E n (Fin k) x M hM
end GlobalTheory.CompanionTheory.DegreeBasis
