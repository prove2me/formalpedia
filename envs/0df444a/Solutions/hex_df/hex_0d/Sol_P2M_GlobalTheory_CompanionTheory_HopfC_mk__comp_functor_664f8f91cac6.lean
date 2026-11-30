-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_HopfC_mk__comp_functor_664f8f91cac6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:26.952763+00:00
-- url     : https://prove2.me/submissions/ee551d29-8b5c-4e6e-b18a-1278f78c1ddb

import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_ed.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeComparisonIndependentOfChoice
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {C D : Type} [Category.{0} C] [Category.{0} D] (G : C ⥤ D) {T T' T'' : C}
    (φ : T ⟶ T') (ψ : T' ⟶ T'') :
    (ComposableArrows.mk₂ φ ψ ⋙ G : ComposableArrows D 2) = ComposableArrows.mk₂ (G.map φ) (G.map ψ) :=
  ComposableArrows.ext₂ rfl rfl rfl (by show G.map φ = 𝟙 _ ≫ G.map φ ≫ 𝟙 _; simp)
    (by show G.map ψ = 𝟙 _ ≫ G.map ψ ≫ 𝟙 _; simp)
end GlobalTheory.CompanionTheory.HopfC
