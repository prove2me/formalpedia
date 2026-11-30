-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuperHomot.trL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:02:06.56013+00:00
-- url     : https://prove2.me/submissions/e3eff152-5a93-4105-92df-f2952f828368

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.CompanionTheory.SuperHomot
theorem _root_.solution (X : V →L[ℂ] V) : trL X = LinearMap.trace ℂ V (X : V →ₗ[ℂ] V) := rfl
end GlobalTheory.CompanionTheory.SuperHomot
