-- Prove2me | solution 1 for GlobalTheory.QCoh.assPoints_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:09:12.32781+00:00
-- url     : https://prove2.me/submissions/561e2f66-efa9-4797-b59e-07da3682abca

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_dd.hex_eb.Thm_GlobalTheory_QCoh_restrictStalkAddEquiv_smul
import Theorems.hex_a2.hex_ed.Thm_GlobalTheory_QCoh_mem_assPoints_iff_exists_pow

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
theorem _root_.solution {Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g] :
    assPoints (F.restrict g) = g ⁻¹' assPoints F := by
  ext y
  rw [Set.mem_preimage, mem_assPoints_iff_exists_pow, mem_assPoints_iff_exists_pow]
  refine (restrictStalkAddEquiv F g y).toEquiv.exists_congr fun t ↦ ?_
  rw [(ConcreteCategory.bijective_of_isIso (g.stalkMap y)).2.forall]
  refine forall_congr' fun r ↦ iff_congr (exists_congr fun n ↦ ?_)
    (not_congr (isUnit_map_iff (g.stalkMap y).hom r))
  rw [← map_pow, ← (restrictStalkAddEquiv F g y).map_eq_zero_iff, restrictStalkAddEquiv_smul]
  rfl
end GlobalTheory.QCoh
