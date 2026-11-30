-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EigTorus.exists_common_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:59:21.029179+00:00
-- url     : https://prove2.me/submissions/9e9637fd-0b9d-4f06-bd01-149348f67c64

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_97.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestBis
import Definitions.hex_87.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwGLOfDiag
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_fe.hex_fd.Thm_UpperTheory_Reformulated_B_Ygb8_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EigTorus
namespace GlobalTheory.CompanionTheory.EigTorus
theorem _root_.solution : ∀ (d : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {I : Type} (T : I → Module.End ℂ E), (∀ a b, Commute (T a) (T b)) → Module.finrank ℂ E = d → 0 < d →
    ∃ w : E, w ≠ 0 ∧ ∃ c : I → ℂ, ∀ i, T i w = c i • w :=
  _root_.UpperTheory.Reformulated.B.Ygb8.main
end GlobalTheory.CompanionTheory.EigTorus
