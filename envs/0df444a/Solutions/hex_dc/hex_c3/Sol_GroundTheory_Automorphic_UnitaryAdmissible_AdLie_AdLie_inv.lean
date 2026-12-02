-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.AdLie_AdLie_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:44.955455+00:00
-- url     : https://prove2.me/submissions/2d0b6c11-6b4b-4c38-ae5b-708a4cf70db3

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Theorems.hex_ae.hex_2b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_inv_Ad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open Module Set GKTensor
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (g : G) (Y : h.lieSubalgebra) : h.AdLie g (h.AdLie g⁻¹ Y) = Y := by
  show h.toLie (h.Ad g (h.Ad g⁻¹ (h.ofLie Y))) = Y
  have e := h.Ad_inv_Ad g⁻¹ (h.ofLie Y)
  rw [inv_inv] at e
  rw [e]
  rfl
end GroundTheory.Automorphic.UnitaryAdmissible
