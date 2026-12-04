-- Prove2me | solution 1 for GlobalTheory.TorsionCover.card_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:41:37.30816+00:00
-- url     : https://prove2.me/submissions/2ec16fbc-cc08-433d-8220-f79962e42ebc

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_bb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteEtaleCoverConstantTorsion
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_ae.hex_d9.Thm_GlobalTheory_UU_TorsionCount_card_torsion_points_unconditional
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.TorsionCover
variable {S : Scheme.{0}}
namespace GlobalTheory.TorsionCover
theorem _root_.solution (A : Over S) [GrpObj A] {g : ℕ} (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) {k : Type} [Field k] [IsAlgClosed k] (t : Sp k ⟶ S) {n : ℕ}
    (hn : (n : k) ≠ 0) : Nat.card {x : Over.mk t ⟶ A // x ^ n = 1} = n ^ (2 * g) := by
  have h := isGrpPullback_pullback A t
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} g
  have key := GlobalTheory.UU.TorsionCount.card_torsion_points_unconditional k _ g n
    (GlobalTheory.PolPull.isAbelianScheme_of_isGrpPullback hA h)
    (MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension g) h.1 hg) hn
  have e : (𝟙_ (Over (Sp k))).hom ≫ t = t := Category.id_comp t
  rw [← e, ← key]
  let Φ := GlobalTheory.ObjPull.pushEquiv h (𝟙_ (Over (Sp k)))
  exact (Nat.card_congr (Φ.toEquiv.subtypeEquiv fun x => by
    rw [← map_eq_one_iff Φ Φ.injective, map_pow]; rfl)).symm
end GlobalTheory.TorsionCover
