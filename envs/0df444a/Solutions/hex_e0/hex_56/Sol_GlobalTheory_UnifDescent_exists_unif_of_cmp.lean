-- Prove2me | solution 1 for GlobalTheory.UnifDescent.exists_unif_of_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:28.652284+00:00
-- url     : https://prove2.me/submissions/490ea672-f6c3-4b73-ac42-ae3320cd4778

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEqIffExpansionEq
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_42.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijOfOnto
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfExpBij
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfLaws
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_30.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationChartValueFormsCorrespondStatement
import Definitions.hex_70.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBaseStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnifOfCmp
import Theorems.hex_35.hex_45.Thm_GlobalTheory_UnifDescent_expBij_descends
import Theorems.hex_92.hex_90.Thm_GlobalTheory_UnifDescent_level_of_cmp
import Theorems.hex_16.hex_2b.Thm_GlobalTheory_UnifDescent_exists_expandsAt
import Theorems.hex_dc.hex_20.Thm_GlobalTheory_T_uniformisation_chart_value_forms_correspond
import Theorems.hex_8d.hex_e8.Thm_GlobalTheory_isPullUnif_iff_stalks
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifDescent
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
namespace GlobalTheory.UnifDescent
theorem _root_.solution : Laws → Laws2 → Ega → ∀ (R V : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing V] [IsDomain V] (I : Ideal R) (I' : Ideal V), AdmBase R I → AdmBase V I' → I ≠ ⊤ → ∀ φ : R →+* V, Function.Injective φ → I.map φ ≤ I' → ∀ (D : DegData R I) (D' : DegData V I') (A : PolAV (Sp (FractionRing R))) (A' : PolAV (Sp (FractionRing V))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (G' : Over (Spec (CommRingCat.of V))) [GrpObj G'] [IsCommMonObj G'] (U : PreU I D.toPre A G) (U' : PreU I' D'.toPre A' G') (U₀' : Unif I' D' A' G') (F : G'.left ⟶ G.left) (C : Cmp φ U U' F) (hD : IsPullDeg φ D.toPre D'.toPre), Under U' U₀'.toUnifPre → hD.e.hom.left ≫ pullback.fst _ _ = C.β → HEq hD.w C.v → hD.xe = C.xe → ∃ (U₀ : Unif I D A G) (bc : G' ≅ (Over.pullback (specOf φ)).obj G), Under U U₀.toUnifPre ∧ IsMonHom bc.hom ∧ bc.hom.left ≫ pullback.fst _ _ = F ∧ IsPullUnif φ hD bc U₀ U₀' := by
  intro hL hL₂ hE R V _ _ _ _ _ I I' hR hV hI φ hφ hII D D' A A' G _ _ G' _ _ U U' U₀' F C hD hU' hβ hv hx
  obtain ⟨U₀, hU⟩ := (GlobalTheory.T.uniformisation_chart_value_forms_correspond hL hL₂ R I D A G U.semi).2.1 U
  obtain ⟨wL, hwL, ⟨he, hrig⟩, hlev⟩ := level_of_cmp hII U U' U₀ U₀'.toUnifPre hU hU' C hD hβ hv hx
  have hexp : ∀ k : ℕ, 1 ≤ k → U₀.ExpBij k := fun k hk =>
    expBij_descends hL hL₂ hR hV hφ hD U.semi U'.semi U₀ U₀' C.pb wL hwL hlev hk
      (exists_expandsAt hL hL₂ hE hR hI U U₀ hU k)
  obtain ⟨bc, hbc, hF⟩ := grpPullback_iso C.pb (isGrpPullback_pullback G (specOf φ))
  clear hβ hv hx C
  subst hF
  exact ⟨⟨U₀, hexp⟩, bc, hU, hbc, rfl,
    (isPullUnif_iff_stalks R V I I' φ D D' hD A A' G G' bc ⟨U₀, hexp⟩ U₀').2 ⟨wL, hwL, he, hrig, hlev⟩⟩
end GlobalTheory.UnifDescent
