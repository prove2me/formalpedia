-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.mem_smoothVectors_comp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:44.93254+00:00
-- url     : https://prove2.me/submissions/fd4ab390-b641-4723-8dc4-2df42781d4a3

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [Group G₂]
  [TopologicalSpace G₂] [IsTopologicalGroup G₂] (e : G₁ ≃ₜ* G₂) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (ρ : Representation ℂ G₂ W)
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {v : W} :
    v ∈ smoothVectors (ρ.comp e.toMonoidHom) ↔ v ∈ smoothVectors ρ := by
  rw [mem_smoothVectors, mem_smoothVectors]
  have : (stabilizerOf (ρ.comp e.toMonoidHom) v : Set G₁) = e ⁻¹' (stabilizerOf ρ v : Set G₂) :=
    rfl
  rw [this]
  exact e.toHomeomorph.isOpen_preimage
end GroundTheory.Automorphic.GodementJacquet
