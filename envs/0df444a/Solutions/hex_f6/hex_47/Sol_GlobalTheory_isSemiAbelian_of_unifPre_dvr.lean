-- Prove2me | solution 1 for GlobalTheory.isSemiAbelian_of_unifPre_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:48:34.293904+00:00
-- url     : https://prove2.me/submissions/b0ed390f-602f-4bce-a6af-520600289b5b

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Theorems.hex_4d.hex_aa.Thm_GlobalTheory_quasiCompact_of_fibres_dvr
import Theorems.hex_29.hex_e0.Thm_GlobalTheory_ZJ_isSemiAbelian_of_fibres_dvr
import Theorems.hex_c0.hex_80.Thm_GlobalTheory_gtCoord_isGt
import Theorems.hex_2c.hex_06.Thm_GlobalTheory_isSemiAbelian_of_grpIso
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_isSemiAbelian_of_isGt
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G], UnifPre (maximalIdeal V) D A G → IsSemiAbelian G := by
  intro V _ _ _ D A G _ _ U
  obtain ⟨E, -, -, -, -, hE⟩ := gtCoord_isGt V (maximalIdeal V) D.toPre 0 G ⟨U.gt 0⟩
  have h0 := isSemiAbelian_of_isGt _ E _ hE
  have := U.gen_hom
  have hK : IsSemiAbelian ((Over.pullback (jK V)).obj G) :=
    isSemiAbelian_of_grpIso U.gen (isSemiAbelian_of_isAbelianScheme A.A A.isAb)
  let ρ : V ⧸ (maximalIdeal V) ^ (0 + 1) →+* ResidueField V :=
    Ideal.Quotient.factor (Ideal.pow_le_self (by norm_num))
  have hr : spMap (residue V) = spMap ρ ≫ thick V (maximalIdeal V) 0 := by
    rw [← Spec.map_comp]
    congr 1
  have hk : IsSemiAbelian ((Over.pullback (spMap (residue V))).obj G) := by
    rw [hr]
    exact isSemiAbelian_of_grpIso (pullCompIso (spMap ρ) (thick V (maximalIdeal V) 0) G)
      (IsSemiAbelian.pullback (spMap ρ) _ h0)
  exact ZJ.isSemiAbelian_of_fibres_dvr V G U.smooth U.separated
    (quasiCompact_of_fibres_dvr V G.hom hk.quasiCompact hK.quasiCompact) hk hK
end GlobalTheory
