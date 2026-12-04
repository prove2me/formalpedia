-- Prove2me | solution 1 for GlobalTheory.QkRationalExt.qkExt_qkExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:27.156764+00:00
-- url     : https://prove2.me/submissions/4e160206-0bb5-4d45-9269-40e6dedff9ad

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_14.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrExtensionQkPointsRational
import Theorems.hex_8d.hex_34.Thm_GlobalTheory_QkRationalExt_qkExt_g
import Theorems.hex_e8.hex_eb.Thm_GlobalTheory_QkRationalExt_qkExt_y
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_61.hex_d8.Thm_GlobalTheory_QkNumberField_gtExt_gtExt
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_6f.hex_70.Thm_GlobalTheory_TauTwist_QkRel_qkExt
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.QForm (QVal IsQ bOf)
open GlobalTheory GlobalTheory.QkRationalExt
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.QkNumberField
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'}
namespace GlobalTheory.QkRationalExt
theorem _root_.solution (hB : D.TauBimult) {F F' F'' : Type} [Field F] [Algebra (FractionRing R) F] [Field F']
    [Algebra (FractionRing R) F'] [Field F''] [Algebra (FractionRing R) F''] (f : F →+* F')
    (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F') (f' : F' →+* F'')
    (hf' : f'.comp (algebraMap (FractionRing R) F') = algebraMap (FractionRing R) F'') (f'' : F →+* F'')
    (hf'' : f''.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F'') (e : f'.comp f = f'')
    {k : ℕ} (z : QkPt D F k) : qkExt hB f' hf' (qkExt hB f hf z) = qkExt hB f'' hf'' z := by
  refine qk_ext ?_ ?_
  · rw [qkExt_y, qkExt_y, qkExt_y]
  · rw [qkExt_g, qkExt_g, qkExt_g]
    exact gtExt_gtExt f hf f' hf' f'' hf'' e z.g
end GlobalTheory.QkRationalExt
