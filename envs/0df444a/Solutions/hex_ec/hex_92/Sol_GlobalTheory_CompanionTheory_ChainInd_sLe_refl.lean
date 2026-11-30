-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChainInd.sLe_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:33:14.05692+00:00
-- url     : https://prove2.me/submissions/9b7d9bda-fbab-4c19-95de-43db6b64aa03

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.ChainInd
theorem _root_.solution (e : Fin m → SignType) : SLe e e := by
  intro i _
  rfl
end GlobalTheory.CompanionTheory.ChainInd
