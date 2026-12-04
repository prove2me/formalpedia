-- Prove2me | solution 1 for GlobalTheory.T.degree_under_translation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:47.78463+00:00
-- url     : https://prove2.me/submissions/43e205b7-3976-42fc-b122-9945c1a0bb54

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeUnderTranslation
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_bf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeUnderTranslationStatement
import Theorems.hex_67.hex_d4.Thm_GlobalTheory_CompanionTheory_DegMoveProof_degMove_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : MulF → MulI → SzFin → FinSupp → DegBasisG → DegMove := by
  first | exact @GlobalTheory.CompanionTheory.DegMoveProof.degMove_of | exact GlobalTheory.CompanionTheory.DegMoveProof.degMove_of | (intros; apply GlobalTheory.CompanionTheory.DegMoveProof.degMove_of <;> assumption)
end _root_.GlobalTheory.T
