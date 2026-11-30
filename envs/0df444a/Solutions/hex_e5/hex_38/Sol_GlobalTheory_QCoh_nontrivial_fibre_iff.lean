-- Prove2me | solution 1 for GlobalTheory.QCoh.nontrivial_fibre_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:44.986705+00:00
-- url     : https://prove2.me/submissions/850d0398-bc67-407c-bd47-6460a81e463e

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_bf.hex_31.Thm_GlobalTheory_QCoh_notMem_support_iff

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
theorem _root_.solution [IsFiniteQC F] {x : X} : Nontrivial (fibre F x) ↔ x ∈ support F := by
  rw [← not_iff_not, not_nontrivial_iff_subsingleton, notMem_support_iff]
  exact IsLocalRing.subsingleton_tensorProduct
end GlobalTheory.QCoh
