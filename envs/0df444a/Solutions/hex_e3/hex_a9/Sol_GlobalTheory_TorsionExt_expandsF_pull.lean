-- Prove2me | solution 1 for GlobalTheory.TorsionExt.expandsF_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:34.283601+00:00
-- url     : https://prove2.me/submissions/a3bb437a-89d4-4b7a-9f97-22d34197da5c

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfPush
import Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaActs
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Theorems.hex_42.hex_c3.Thm_GlobalTheory_TorsionExt_isoRelM_pull
import Theorems.hex_5a.hex_31.Thm_GlobalTheory_TorsionExt_expandsG_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.TorsionExt
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar
variable {R : Type} [CommRing R] [IsDomain R]
variable (E F : Type) [Field F] [Algebra (FractionRing R) F] [Field E] [Algebra (FractionRing R) E] [Algebra E F]
  [IsScalarTower (FractionRing R) E F]
variable {E F}
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
namespace GlobalTheory.TorsionExt
theorem _root_.solution (hG : GlobalFnsSt) {k : ℕ} {w : W0 U} {t : AbSec A E k} {s : Fam D.toPre E k}
    (h : U.ExpandsF E k w t s) : U.ExpandsF F k w (abPull E F A k t) (famPull D.toPre E F hG k s) := by
  obtain ⟨v, a, b⟩ := h
  refine ⟨grpPull E F U k v, ?_, expandsG_pull U hG b⟩
  have g : U.genF F ≫ fieldMap (R := R) E F ▷ A.A = fieldMap (R := R) E F ▷ _ ≫ U.genF E := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have g' : (U.genF F).left ≫ (fieldMap (R := R) E F ▷ A.A).left =
      (fieldMap (R := R) E F ▷ (Over.pullback (jK R)).obj G).left ≫ (U.genF E).left := congrArg (fun q => q.left) g
  exact isoRelM_pull a (whisker_fst E F A.A) (whisker_fst E F ((Over.pullback (jK R)).obj G)) _ _
    (whisker_snd E F ((Over.pullback (jK R)).obj G)) g'
end GlobalTheory.TorsionExt
