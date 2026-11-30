-- Prove2me | solution 1 for GlobalTheory.QCoh.suppDim_eq_bot_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:59:02.74954+00:00
-- url     : https://prove2.me/submissions/4f6a1de8-0c1d-4b96-8ade-dea6120cc5a3

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_01.hex_43.Thm_GlobalTheory_QCoh_support_eq_empty_iff
import Theorems.hex_ea.hex_ee.Thm_GlobalTheory_QCoh_topologicalKrullDim_eq_bot_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
namespace GlobalTheory.QCoh
theorem _root_.solution : suppDim F = ⊥ ↔ IsZero F := by
  rw [suppDim, topologicalKrullDim_eq_bot_iff, Set.isEmpty_coe_sort, support_eq_empty_iff]
end GlobalTheory.QCoh
