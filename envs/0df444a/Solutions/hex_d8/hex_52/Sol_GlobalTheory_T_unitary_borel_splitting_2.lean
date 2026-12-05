-- Prove2me | solution 2 for GlobalTheory.T.unitary_borel_splitting
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:25:13.913578+00:00
-- url     : https://prove2.me/submissions/583f5b4e-b382-43fb-b9f5-2222cf28c827

import Mathlib
import Definitions.hex_94.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBorelSplitting
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_46.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBorelSplittingStatement
import Theorems.hex_85.hex_b9.Thm_GlobalTheory_CompanionTheory_BorelSplit_borelSplitU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
theorem _root_.solution : PositivityTheory.SphericalProduct.BorelSplitU := by
  first
  | exact GlobalTheory.CompanionTheory.BorelSplit.borelSplitU
  | (intros; exact GlobalTheory.CompanionTheory.BorelSplit.borelSplitU)
  | (apply GlobalTheory.CompanionTheory.BorelSplit.borelSplitU <;> first | assumption | infer_instance)
