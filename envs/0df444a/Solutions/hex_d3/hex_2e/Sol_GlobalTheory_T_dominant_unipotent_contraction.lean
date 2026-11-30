-- Prove2me | solution 1 for GlobalTheory.T.dominant_unipotent_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:05:08.442291+00:00
-- url     : https://prove2.me/submissions/0b3aed9e-6eb4-4d82-b085-de61eb5e71ef

import Mathlib
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContraction
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_97.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContractionStatement
import Theorems.hex_1a.hex_93.Thm_GlobalTheory_CompanionTheory_DomUnitary_domU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SphericalProduct.DomU := by
  first | exact @GlobalTheory.CompanionTheory.DomUnitary.domU | exact GlobalTheory.CompanionTheory.DomUnitary.domU | (intros; apply GlobalTheory.CompanionTheory.DomUnitary.domU <;> assumption)
end _root_.GlobalTheory.T
