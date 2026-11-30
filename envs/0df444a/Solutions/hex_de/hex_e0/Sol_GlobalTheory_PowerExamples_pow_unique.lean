-- Prove2me | solution 1 for GlobalTheory.PowerExamples.pow_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:15:14.300835+00:00
-- url     : https://prove2.me/submissions/f0eb168f-5f61-497e-9232-3b382781e5f3

import Mathlib
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LcgLinCombEqProd
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullGenBoxGen
import Definitions.hex_6c.hex_4f.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_IsIsoPullbackHom
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_BoxCubicalUnconditional
import Theorems.hex_a7.hex_54.Thm_GlobalTheory_PowerExamples_hom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowerExamples
variable {S : Scheme.{0}}
namespace GlobalTheory.PowerExamples
theorem _root_.solution {G₁ G₂ G : Over S} [GrpObj G₁] [GrpObj G₂] [GrpObj G] {j : ℕ}
    (p : IsPowGrp G₁ G j) (q : IsPowGrp G₂ G j) :
    ∃ e : G₁ ≅ G₂, IsMonHom e.hom ∧ ∀ i, e.hom ≫ q.pr i = p.pr i := by
  have he : ∀ i, (p.lim.conePointUniqueUpToIso q.lim).hom ≫ q.pr i = p.pr i := fun i =>
    p.lim.conePointUniqueUpToIso_hom_comp q.lim ⟨i⟩
  refine ⟨p.lim.conePointUniqueUpToIso q.lim, ⟨hom_ext q fun i => ?_, hom_ext q fun i => ?_⟩, he⟩
  · have := p.hom i; have := q.hom i
    erw [Category.assoc, he i, IsMonHom.one_hom, IsMonHom.one_hom]
  · have := p.hom i; have := q.hom i
    erw [Category.assoc, he i, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom (q.pr i),
      ← Category.assoc, tensorHom_comp_tensorHom, he i]
end GlobalTheory.PowerExamples
