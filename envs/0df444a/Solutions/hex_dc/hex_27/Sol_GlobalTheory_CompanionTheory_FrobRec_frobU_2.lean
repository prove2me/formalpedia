-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.FrobRec.frobU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:48.481755+00:00
-- url     : https://prove2.me/submissions/6b2f213c-4025-4344-a49e-7833f7ceba13

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_46.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBorelSplittingStatement
import Definitions.hex_25.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryFrobeniusReciprocity
import Theorems.hex_e6.hex_79.Thm_GlobalTheory_CompanionTheory_FrobRec_frobU_of_split
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_T_unitary_borel_splitting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobRec
namespace GlobalTheory.CompanionTheory.FrobRec
theorem _root_.solution : FrobU := frobU_of_split GlobalTheory.T.unitary_borel_splitting
end GlobalTheory.CompanionTheory.FrobRec
