-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2ProductCompleteness.map_mul_tensorMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:39:39.145285+00:00
-- url     : https://prove2.me/submissions/76761ba8-9af5-41f6-9969-949adb56c18e

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c0.hex_1f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2ProductCompleteness_EqSmulOfMemWindowOrbitClosure
import Theorems.hex_98.hex_0f.Thm_GroundTheory_Automorphic_GL2ProductCompleteness_tensorMap_repW
import Theorems.hex_08.hex_4f.Thm_GroundTheory_Automorphic_GL2ProductCompleteness_map_tensorMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate ComplexStarModule
open Set Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2ProductCompleteness
set_option linter.unusedSectionVars false
variable {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (τ : UnitaryRep G V) (ι₁ : G₁ →* G) (ι₂ : G₂ →* G)
variable (D : Submodule ℂ V) [CompleteSpace D]
variable {τ ι₁ ι₂ D}
variable {v : V}
namespace GroundTheory.Automorphic.GL2ProductCompleteness
theorem _root_.solution (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1)
    (hι₁ : Continuous ι₁) {x : V} (hx : x ∈ D) (a : G₁) (b : G₂) (w : orbitClosure τ ι₁ v) :
    τ (ι₁ a * ι₂ b) (tensorMap τ ι₁ v x w) =
      tensorMap τ ι₁ v (τ (ι₂ b) x) (repW τ ι₁ hι₁ v a w) := by
  rw [UnitaryRep.map_mul_apply, map_tensorMap hs hv hvn hx,
    tensorMap_repW hs hv hvn hι₁ (hs.mem₂ b hx)]
end GroundTheory.Automorphic.GL2ProductCompleteness
