-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.finite_sections_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:32:00.527156+00:00
-- url     : https://prove2.me/submissions/7cb139af-9326-4df6-a149-611b2b780dde

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (U : (projectiveSpace A n).Opens) :
    Module.Finite Γ(projectiveSpace A n, U) Γ(𝟙_ (projectiveSpace A n).Modules, U) := by
  let one : Γ(𝟙_ (projectiveSpace A n).Modules, U) := (show Γ(projectiveSpace A n, U) from 1)
  refine ⟨⟨{one}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  rw [Finset.coe_singleton, Submodule.mem_span_singleton]
  exact ⟨(show Γ(projectiveSpace A n, U) from x), mul_one (show Γ(projectiveSpace A n, U) from x)⟩
end GroundTheory.Arith.SchemeCoh.ProjSpace
