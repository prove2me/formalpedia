-- Prove2me | solution 1 for GlobalTheory.SS.AmpCub.square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:44.754534+00:00
-- url     : https://prove2.me/submissions/044379d2-329c-4f20-9968-7c9d06bd9df4

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_cd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVarietyStatement
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_f2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNonzeroLocusEqOfIsAffineOpen
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmpleCubSpFibre
import Theorems.hex_ba.hex_d9.Thm_GlobalTheory_SS_AmpCub_cube_pts
import Theorems.hex_c2.hex_b7.Thm_GlobalTheory_SS_AmpCub_cubeCls_three
import Theorems.hex_97.hex_3a.Thm_GlobalTheory_AmpleStabFinite_pull_spec_local
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.AmpCub
open GlobalTheory.CechPic GlobalTheory.TripleExt GlobalTheory.EndOnTorsion GlobalTheory.AmpleStabFinite GlobalTheory.AbLaw
variable {k : Type} [Field k] {H : Over (Sp k)} [GrpObj H] [IsCommMonObj H]
namespace GlobalTheory.SS.AmpCub
theorem _root_.solution {c : CechPic.Pic H.left} (hc : cubeCls (x3 H) c = 0) (a : 𝟙_ (Over (Sp k)) ⟶ H) :
    CechPic.pull (transl a).hom.left c + CechPic.pull (transl a⁻¹).hom.left c = (2 : ℤ) • c := by
  have z : ∀ b : 𝟙_ (Over (Sp k)) ⟶ H, CechPic.pull (toUnit H ≫ b).left c = 0 := fun b => by
    rw [Over.comp_left, pull_comp]
    exact (congrArg _ (pull_spec_local (K := k) b.left c)).trans (map_zero _)
  have h := cube_pts hc ![toUnit H ≫ a, toUnit H ≫ a⁻¹, 𝟙 H]
  have e : (toUnit H ≫ a) * (toUnit H ≫ a⁻¹) = 1 := by
    rw [← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one]
  have o : CechPic.pull (1 : H ⟶ H).left c = 0 := z η[H]
  rw [cubeCls_three, e, _root_.one_mul, z, z, o, Over.id_left, pull_id] at h
  change CechPic.pull ((toUnit H ≫ a) * 𝟙 H).left c + CechPic.pull ((toUnit H ≫ a⁻¹) * 𝟙 H).left c = _
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel
end GlobalTheory.SS.AmpCub
