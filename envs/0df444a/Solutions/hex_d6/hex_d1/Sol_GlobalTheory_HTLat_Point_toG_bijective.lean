-- Prove2me | solution 1 for GlobalTheory.HTLat.Point.toG_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:19:43.865671+00:00
-- url     : https://prove2.me/submissions/d8f4dc2f-5c36-483f-8bcf-4e60918a8a8f

import Mathlib
import Definitions.hex_c2.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StAvDefs
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_ed.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueIsAl
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsGenericPointHom
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLim
import Definitions.hex_91.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCharacterExtAndExistsOfIntegralPoints
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
import Theorems.hex_44.hex_95.Thm_GlobalTheory_HTLat_Point_red_toG
import Theorems.hex_73.hex_18.Thm_GlobalTheory_AdicPt_existsUnique_lim
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateImage
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
attribute [instance] Point.grpG Point.commG Point.grpGt Point.commGt
open GlobalTheory.HTLat.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.HTLat.Point
theorem _root_.solution : Function.Bijective P.toG := by
  have := P.isLocalRing
  have hp : ¬IsUnit (p : O) := Fact.out
  refine ⟨fun x y hxy => P.hom_ext_red fun m => (P.cmp _ (nilp m)).injective ?_, fun Q => ?_⟩
  · rw [← P.red_toG, ← P.red_toG, hxy]
  · obtain ⟨x, hx, -⟩ := GlobalTheory.AdicPt.existsUnique_lim O O (p : O) hp inferInstance P.Gt
      (fun m => (P.cmp _ (nilp m)).symm (ptMap (red p O m) ≫ Q)) (fun m => (P.cmp _ (nilp m)).injective (by
        rw [P.cmp_nat _ _ (nilp (m + 1)) (nilp m), MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
          ← Category.assoc, factor_red]))
    refine ⟨x, P.hom_ext_red fun m => ?_⟩
    rw [P.red_toG, hx m]
    rw [MulEquiv.apply_symm_apply]
end GlobalTheory.HTLat.Point
