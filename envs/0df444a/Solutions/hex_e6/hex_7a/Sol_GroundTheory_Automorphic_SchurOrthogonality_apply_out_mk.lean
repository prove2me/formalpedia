-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.apply_out_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:25.356154+00:00
-- url     : https://prove2.me/submissions/6430c353-d96a-4522-b425-0ef58e990168

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] {Z : Subgroup G} {β : Type*} {F : G → β}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (g : G) :
    F (QuotientGroup.mk g : G ⧸ Z).out = F g := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z g
  rw [hz]
  exact hF g z z.2
end GroundTheory.Automorphic.SchurOrthogonality
