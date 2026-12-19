-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.LeviPoint.mat_inv_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:12:37.296994+00:00
-- url     : https://prove2.me/submissions/74442530-9270-4091-ab07-5dc03f784a3f

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibleStatement
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilTranslationActionStatement
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTorusEvaluationStatement
import Definitions.hex_49.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorUnitaryCompatible
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Definitions.hex_51.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLocalPartTripleIdentity
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_6c.hex_d1.Thm_GlobalTheory_ThK_TorusCentre_mat_mul
import Theorems.hex_6b.hex_df.Thm_GlobalTheory_ThK_TorusCentre_mat_one
import Theorems.hex_ea.hex_d0.Thm_GlobalTheory_UnipLine_mat_mul
import Theorems.hex_6c.hex_08.Thm_GlobalTheory_UnipLine_mat_one
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.LeviPoint
namespace GlobalTheory.ThK.LemF.LeviPoint
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} (m : UA σ W.J) (t : (AE F E)ˣ) (x : Fin d → AE F E)
    (h : mat m *ᵥ x = (t : AE F E) • x) : mat m⁻¹ *ᵥ x = ((t⁻¹ : (AE F E)ˣ) : AE F E) • x := by
  have h1 : mat m⁻¹ *ᵥ (mat m *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, ← GlobalTheory.StabHaar.mat_mul, inv_mul_cancel, GlobalTheory.StabHaar.mat_one, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, Units.inv_mul, one_smul]
end GlobalTheory.ThK.LemF.LeviPoint
