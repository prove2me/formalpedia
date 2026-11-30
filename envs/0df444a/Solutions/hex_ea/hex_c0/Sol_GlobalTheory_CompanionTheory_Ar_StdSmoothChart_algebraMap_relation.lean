-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.algebraMap_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:17:48.278485+00:00
-- url     : https://prove2.me/submissions/d3d8cd0b-6329-4837-9029-4440f61b49d4

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution (P : Algebra.SubmersivePresentation R A ι σ) (j : σ) :
    algebraMap P.Ring A (P.relation j) = 0 := by
  rw [P.algebraMap_apply, P.aeval_val_relation]
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
