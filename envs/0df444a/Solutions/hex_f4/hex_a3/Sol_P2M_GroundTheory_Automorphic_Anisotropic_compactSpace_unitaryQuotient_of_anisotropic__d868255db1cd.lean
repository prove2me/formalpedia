-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_Anisotropic_compactSpace_unitaryQuotient_of_anisotropic__d868255db1cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:24.853599+00:00
-- url     : https://prove2.me/submissions/f361f6a4-93b4-4109-95d9-58bf4c2cbffd

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Theorems.hex_be.hex_11.Thm_GroundTheory_Automorphic_Anisotropic_exists_isCompact_unitary
import Theorems.hex_1b.hex_8d.Thm_GroundTheory_Global_IdeleClassGroup_continuous_mk
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable [NumberField K]
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (hH : IsUnit H.det)
    (haniso : ∀ ξ : ι → K ⊗[K] E, hermValue K H K ξ = 0 → ξ = 0) :
    CompactSpace (RightCosetSpace (unitaryDiagonal K H).range) := by
  obtain ⟨Ω, hΩ, hdec⟩ := exists_isCompact_unitary H hH haniso
  have himage : RightCosetSpace.mk (unitaryDiagonal K H).range '' Ω = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨u, rfl⟩ := RightCosetSpace.mk_surjective _ q
    obtain ⟨θ, hθ, hθu⟩ := hdec u
    exact ⟨θ⁻¹ * u, hθu, RightCosetSpace.mk_eq_mk_iff.2 ⟨⟨θ⁻¹, inv_mem hθ⟩, rfl⟩⟩
  exact ⟨by rw [← himage]; exact hΩ.image (RightCosetSpace.continuous_mk _)⟩
end GroundTheory.Automorphic.Anisotropic
