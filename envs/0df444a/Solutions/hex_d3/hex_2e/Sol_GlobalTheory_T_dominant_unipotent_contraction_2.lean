-- Prove2me | solution 2 for GlobalTheory.T.dominant_unipotent_contraction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T03:54:56.788931+00:00
-- url     : https://prove2.me/submissions/4ecdbe81-5708-4e17-97b2-fdb66f793a12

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
theorem solution : PositivityTheory.SphericalProduct.DomU := by
  first
  | exact GlobalTheory.CompanionTheory.DomUnitary.domU
  | (intros; exact GlobalTheory.CompanionTheory.DomUnitary.domU)
  | (apply GlobalTheory.CompanionTheory.DomUnitary.domU <;> first | assumption | infer_instance)
