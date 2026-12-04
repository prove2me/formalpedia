-- Prove2me | solution 1 for GlobalTheory.ArcOfPoint.genRel_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:34:07.323859+00:00
-- url     : https://prove2.me/submissions/3c2c8cba-62be-49d2-97fa-e7b5e9e71141

import Mathlib
import Definitions.hex_ef.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalPair
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_1e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QValPullbackMulRamificationCompleteDvrStatement
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrExtensionQkPointsRationalStatement
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroupStatement
import Definitions.hex_54.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackGenericFibre
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PsiUnitOnRescaleUniformizerOfQValStatement
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialOfNotRangeSubsetAbLocusStatement
import Definitions.hex_08.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsArcDataOfBadReductionFiniteExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_a1.Thm_GlobalTheory_ArcOfPoint_genRel_id_of_val
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b1.hex_56.Thm_GlobalTheory_TauTwist_unitAt_spMap
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.QForm (QVal IsQ bOf)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TauTwist Formalism.L2.Pj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ArcOfPoint
theorem _root_.solution (q : D.X → (FractionRing R)ˣ) (y : D.X) {v : F}
    (h : v = ((Units.map (algebraMap (FractionRing R) F).toMonoidHom (q y))⁻¹ : Fˣ)) :
    GenRel (idW D.P.L) (LB.pullGen _ _ _ (D.psi y) (jFK (R := R) F))
      (LB.pullGen _ _ _ ((rescale D q).psi y) (jFK (R := R) F)) v := by
  subst h
  refine genRel_id_of_val D.P.isLB (DVR.pullGen_isGen _ _ _ _ (D.psi_gen y) _) fun w J hJ => ?_
  refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (congrArg _ ((val_pull hJ _ _ _).trans
    (val_psi_rescale q y _ hJ))).symm)
  have e := unitAt_spMap (𝟙 (Sp F)) (algebraMap (FractionRing R) F) w (q y)
  exact (inv_mul_cancel_left _ _).symm.trans (congrArg₂ (· * ·) ((congrArg (·⁻¹) e).trans (map_inv _ _).symm) rfl)
end GlobalTheory.ArcOfPoint
