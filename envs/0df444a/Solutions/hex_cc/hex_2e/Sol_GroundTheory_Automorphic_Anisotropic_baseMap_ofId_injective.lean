-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.baseMap_ofId_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:16:39.524236+00:00
-- url     : https://prove2.me/submissions/20a3b878-d785-44f2-93cc-b5cca85c91ab

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Theorems.hex_eb.hex_e5.Thm_GroundTheory_Automorphic_Anisotropic_coords_baseMap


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
theorem _root_.solution :
    Function.Injective (baseMap (Algebra.ofId K 𝔸[K]) : K ⊗[K] E → 𝔸[K] ⊗[K] E) := by
  let b := Module.finBasis K E
  intro z z' h
  apply (coords b K).injective
  funext k
  have h1 := congrFun (congrArg (coords b 𝔸[K]) h) k
  rw [coords_baseMap, coords_baseMap] at h1
  exact AdeleRing.algebraMap_injective (𝓞 K) K h1
end GroundTheory.Automorphic.Anisotropic
