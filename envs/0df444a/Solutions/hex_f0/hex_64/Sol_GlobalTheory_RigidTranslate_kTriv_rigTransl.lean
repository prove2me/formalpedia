-- Prove2me | solution 1 for GlobalTheory.RigidTranslate.kTriv_rigTransl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:38:11.649323+00:00
-- url     : https://prove2.me/submissions/be6e15b6-b3c4-4d8b-996d-305cff5bad17

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_85.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullbackSectionNonzeroLocus
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Theorems.hex_b8.hex_a8.Thm_GlobalTheory_RigidTranslate_gen_of_lbIso
import Theorems.hex_1c.hex_2a.Thm_GlobalTheory_RigidTranslate_lbIso_diff_diff
import Theorems.hex_07.hex_1a.Thm_GlobalTheory_RigidTranslate_comp_const
import Theorems.hex_f6.hex_26.Thm_GlobalTheory_PolTranslate_kTriv_transl
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
noncomputable section
open GlobalTheory GlobalTheory.RigidTranslate
open GlobalTheory.CoordToExt GlobalTheory.PolTranslate
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} {t : 𝟙_ (Over S) ⟶ A}
namespace GlobalTheory.RigidTranslate
theorem _root_.solution (ht : t * t = 1) (hL : L.IsLB) (h : Out.KTriv A L) : Out.KTriv A (rigTransl L t) := by
  intro R _ s y hy
  refine kTriv_transl ht hL h R s y fun p => ?_
  obtain ⟨V, hV, c, hc⟩ := hy p
  refine ⟨V, hV, gen_of_lbIso (pull_isLB (DVR.linComb_isLB _ (DVR.linComb_isLB _ hL _ _) _ _) _)
    (pull_isLB (DVR.linComb_isLB _ (pull_isLB hL _) _ _) _)
    (LBIso.chartPull (chartPullPull _ _ _ rfl) (chartPullPull _ _ _ rfl) (lbIso_diff_diff hL _ _ _ _ ?_)) c hc⟩
  rw [comp_const, comp_const]
end GlobalTheory.RigidTranslate
