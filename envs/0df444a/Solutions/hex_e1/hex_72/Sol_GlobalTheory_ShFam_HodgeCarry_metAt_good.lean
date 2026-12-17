-- Prove2me | solution 1 for GlobalTheory.ShFam.HodgeCarry.metAt_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:54:39.927553+00:00
-- url     : https://prove2.me/submissions/ee700509-2f27-4d69-a726-55b31ed8fd4b

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHodgeMetricOffBoundary
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_ShFam_HodgeCarry_unitary_at
import Theorems.hex_31.hex_93.Thm_GlobalTheory_ShFam_HodgeCarry_hodgeFrame_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e7.hex_c0.Thm_GlobalTheory_ArcQ_nonempty_unfWit_of_isUnf
import Theorems.hex_e1.hex_d4.Thm_GlobalTheory_BundleExt_exists_push
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_6f.hex_5f.Thm_GlobalTheory_GlueTwoLB_exists_push
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_7a.hex_c3.Thm_GlobalTheory_LBPush_exists_push
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_33.hex_ca.Thm_GlobalTheory_PointUnif_exists_push
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_5d.hex_18.Thm_GlobalTheory_RigidSections_exists_push
import Theorems.hex_db.hex_a2.Thm_GlobalTheory_ShFam_FinalTheorems_exists_isHodgeFrame_iff
import Theorems.hex_b6.hex_1a.Thm_GlobalTheory_ShFam_FinalTheorems_im_neg_xi
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_55.hex_a9.Thm_GlobalTheory_ShFam_GalCarry_Tw_Push_co
import Theorems.hex_a5.hex_65.Thm_GlobalTheory_ShFam_GalCarry_Tw_exists_push
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_ShFam_GalCarry_Tw_mem_genBd
import Theorems.hex_b5.hex_4f.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_hodge_gram
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_ThetaLocal_exists_push
import Theorems.hex_44.hex_eb.Thm_GlobalTheory_Toroidal_mem_genBd
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_dc.hex_9e.Thm_GlobalTheory_UnitSec_exists_push
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_50.hex_51.Thm_P2M_GlobalTheory_ShFam_GalCarry_Tw_pt___3d123940b38e
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HodgeCarry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.PullbackSections MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open GlobalTheory.LieMet ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.FrameNormLie
attribute [local instance] Over.cartesianMonoidalCategory
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.ShFam.HodgeCarry
theorem _root_.solution (T : Tw s.T.Z) (x x' : ToroidalCompactificationData s) {σ : κ.c.F →+* ℂ} (hσ : Formalism.L2.PjFree.GoodEmb κ.c σ)
    (y : CxPts (genStr s.T.Z) σ) (hy : ¬ LiesIn y (genBd s.T.Z)) : T.MetAt y (x.hodge σ) (x'.hodge σ) := by
  classical
  have hy' : ¬ LiesIn (T.pt y) (genBd s.T.Z) := fun h => hy ((T.mem_genBd _).1 h)
  obtain ⟨f₀, hf₀⟩ := FinalTheorems.exists_isHodgeFrame_iff.2 hy
  obtain ⟨f₁, hf₁⟩ := FinalTheorems.exists_isHodgeFrame_iff.2 hy'
  obtain ⟨k, x₀, h4, hy0, hv0⟩ := hodgeFrame_good hσ hf₀
  obtain ⟨k₁, x₁, g4, hy1, hv1⟩ := hodgeFrame_good hσ hf₁
  obtain ⟨W⟩ := nonempty_unfWit_of_isUnf _ _ _ _ _ _ σ _ _ (s.unf σ hσ).1
  intro f f' hp τ
  obtain ⟨g', hg'⟩ := T.exists_push f₀ rfl (T.pt_ι y)
  have hun := unitary_at T hσ (s.unf σ hσ).1 W (xiR_pos D) (s.im_neg_xi σ) h4 g4 hy0 hy1 rfl hv0 hv1 hg' τ
  rw [x.hodge_gram hf₁ f' τ, x'.hodge_gram hf₀ f (T.emb τ), ← f₁.co_mul g' f' τ, hg'.co hp τ, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (f₁.co g' τ)ᴴ, hun, Matrix.one_mul, Matrix.submatrix_smul]
  congr 1
  rw [conjTranspose_submatrix, ← Matrix.submatrix_mul_equiv _ _ _ (finCongr (T.mult_emb τ)) _]
  rfl
end GlobalTheory.ShFam.HodgeCarry
