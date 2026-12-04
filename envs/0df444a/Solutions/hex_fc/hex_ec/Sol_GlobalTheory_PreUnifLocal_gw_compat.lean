-- Prove2me | solution 1 for GlobalTheory.PreUnifLocal.gw_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:52:22.89183+00:00
-- url     : https://prove2.me/submissions/8b5b54a3-e2dc-4350-98bd-9ed8827714af

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGtCoordOfTorusQuotient
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyFormalUniformisationTowerStatement
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAlgebraisationFormalTowerAmpleStatement
import Definitions.hex_a5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdditiveWeightPointsOfTorusTowerStatement
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubicalBundleRelAmpleOfAmpleFibresStatement
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfClosedFibreLocalRingStatement
import Definitions.hex_88.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinatesCompatOfTorusCompatStatement
import Definitions.hex_3f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreUOfFibres
import Theorems.hex_4d.hex_f5.Thm_GlobalTheory_PreUnifLocal_gw_eq_of_isCPMap
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_48.hex_5f.Thm_GlobalTheory_UU_isCPMap_comp_cancel
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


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
noncomputable section
open GlobalTheory GlobalTheory.PreUnifLocal
variable {S S' : Scheme.{0}} {G : Over S'} {B : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
namespace GlobalTheory.PreUnifLocal
theorem _root_.solution (hG : GlobalFnsSt) [ConnectedSpace S'] [ConnectedSpace G.left] {X : Type} [AddCommGroup X]
    [Module.Free ℤ X] (Q : TQ G X) {S₁ : Scheme.{0}} {G₁ : Over S₁} {H : Over S} [GrpObj G₁] [IsCommMonObj G₁]
    [GrpObj H] [IsCommMonObj H] {P₀ : CP G} {P₁ : CP G₁} {P : CP H} {M : CP B} {t : S' ⟶ S₁} {f₁ : S₁ ⟶ S}
    {f₀ : S' ⟶ S} {m : G.left ⟶ G₁.left} {F₁ : G₁.left ⟶ H.left} {F₀ : G.left ⟶ H.left} {p₁ : G₁.left ⟶ B.left}
    {p₀ : G.left ⟶ B.left} (ef : t ≫ f₁ = f₀) (eF : m ≫ F₁ = F₀) (ep : m ≫ p₁ = p₀)
    (hm : IsGrpPullback G G₁ t m) {hF₀ hF₁ hp₀ hp₁ u₀ u₁ v₀ v₁} (U₀ : IsCPMap P₀ P f₀ F₀ hF₀ u₀)
    (U₁ : IsCPMap P₁ P f₁ F₁ hF₁ u₁) (V₀ : IsCPMap P₀ M f₀ p₀ hp₀ v₀) (V₁ : IsCPMap P₁ M f₁ p₁ hp₁ v₁) {w₀ w₁}
    (W₀ : IsQuotIso u₀ v₀ w₀) (W₁ : IsQuotIso u₁ v₁ w₁) (Z : Scheme.{0}) (x : Z ⟶ G.left) (z : Z) (j k)
    (hj : p₀ (x z) ∈ M.L.L.U j) (hk : F₀ (x z) ∈ P.L.L.U k) :
    gw w₁ (x ≫ m) z j (fun _ => k) = gw w₀ x z j (fun _ => k) := by
  subst ef eF ep
  obtain ⟨r, R, Tr⟩ := (isCPMap_comp_cancel _ _ _ f₁ t H G₁ G P P₁ P₀ F₁ hF₁ u₁ m hm.1.w hF₀ U₁).2
    (fun T x y => Over.OverMorphism.ext (hm.2 T x y _ _ rfl rfl).symm) u₀ U₀
  obtain ⟨v', Tv, V'⟩ := V₁.exists_comp R hp₀
  obtain ⟨c, hc⟩ := exists_chart P₀.L.isLB (x z)
  obtain ⟨d, hd⟩ := exists_chart P₁.L.isLB (m (x z))
  have e₀ := W₀ Z x z j k c hj hk hc
  have e₁ := W₁ Z (x ≫ m) z j k d hj hk hd
  rw [gw_eq_of_isCPMap hG Q V' V₀ Z x z j c hj hc, Tv Z x z j d c hj hd hc, Tr Z x z k d c hk hd hc, e₁,
    _root_.mul_assoc] at e₀
  exact mul_right_cancel e₀
end GlobalTheory.PreUnifLocal
