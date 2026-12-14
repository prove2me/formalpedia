-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.FlDecomp.mem_pull
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:19.305493+00:00
-- url     : https://prove2.me/submissions/b0e233d4-149b-4c3d-8d10-a42ba084f0b5

import Mathlib
import Definitions.hex_1f.hex_c1.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StSandwich
import Definitions.hex_3a.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfFrameWittTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlDecomp
open CompanionTheory.Rg.FlB
variable {L : Type} [NontriviallyNormedField L] {V : Type} [AddCommGroup V] [Module L V]
theorem solution {k : V ≃ₗ[L] V} {Λ : AddSubgroup V} {x : V} : x ∈ pull k Λ ↔ k x ∈ Λ := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
