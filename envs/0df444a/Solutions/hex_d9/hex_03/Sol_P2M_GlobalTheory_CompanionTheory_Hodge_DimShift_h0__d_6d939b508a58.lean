-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__d_6d939b508a58
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:45.5805+00:00
-- url     : https://prove2.me/submissions/e7bef45e-0903-46d4-b44f-b549bd5146fe

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_72.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.DimShift
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Hodge.DimShift
theorem _root_.solution (K : CochainComplex (ModuleCat.{0} R) ℕ) : h0ι K ≫ K.d 0 1 = 0 := by
  unfold GlobalTheory.CompanionTheory.Hodge.DimShift.h0ι
  rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
end GlobalTheory.CompanionTheory.Hodge.DimShift
