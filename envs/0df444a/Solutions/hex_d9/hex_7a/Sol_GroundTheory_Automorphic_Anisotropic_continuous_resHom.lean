-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.continuous_resHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:16:45.065207+00:00
-- url     : https://prove2.me/submissions/eae9270d-b965-44b7-8d12-ff7534ee2e8a

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Theorems.hex_d6.hex_f2.Thm_GroundTheory_Automorphic_Anisotropic_continuous_coords
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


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
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable (R : Type*) [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
local notation "𝒩" => Fintype.card (ι × κ)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution :
    Continuous (resHom (ι := ι) b R : Matrix ι ι (R ⊗[K] E) → Matrix (Fin 𝒩) (Fin 𝒩) R) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  show Continuous fun M : Matrix ι ι (R ⊗[K] E) => coords b R
    (baseBasis b R ((Fintype.equivFin (ι × κ)).symm p).2 *
      M ((Fintype.equivFin (ι × κ)).symm p).1 ((Fintype.equivFin (ι × κ)).symm q).1)
        ((Fintype.equivFin (ι × κ)).symm q).2
  exact (continuous_apply _).comp ((continuous_coords b R).comp
    (continuous_const.mul (continuous_id.matrix_elem _ _)))
end GroundTheory.Automorphic.Anisotropic
