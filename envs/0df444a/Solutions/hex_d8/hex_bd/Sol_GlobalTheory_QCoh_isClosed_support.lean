-- Prove2me | solution 1 for GlobalTheory.QCoh.isClosed_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:54:29.96162+00:00
-- url     : https://prove2.me/submissions/935518cc-0b5b-4efa-8a06-7b57322dbcf8

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_6e.hex_df.Thm_GlobalTheory_QCoh_support_inter_eq_zeroLocus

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
variable (F)
namespace GlobalTheory.QCoh
theorem _root_.solution [IsFiniteQC F] : IsClosed (support F) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, hxU⟩ := exists_affine_mem x
  refine ⟨(X.zeroLocus (U := U) (Module.annihilator Γ(X, U) Γ(F, U)))ᶜ ∩ U, fun y hy hyF ↦ ?_,
    (X.zeroLocus_isClosed _).isOpen_compl.inter U.2, fun h ↦ ?_, hxU⟩
  · exact hy.1 ((support_inter_eq_zeroLocus F hU).le ⟨hyF, hy.2⟩).1
  · exact hx ((support_inter_eq_zeroLocus F hU).ge ⟨h, hxU⟩).1
end GlobalTheory.QCoh
