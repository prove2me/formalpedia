-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Act_C5_continuous_sM__k_57817df37eb8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:21:38.690998+00:00
-- url     : https://prove2.me/submissions/2c137e1b-1306-468d-a67e-5fbe81ff034c

import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_e3.hex_df.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_LiftedSchrodingerDatum
import Definitions.hex_3f.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_BMatK
import Definitions.hex_6e.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_UnipotentNilpotentMulEqZero
import Definitions.hex_b9.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKfourNA
import Definitions.hex_d1.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_EisensteinSecondTerm
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKawayDecG
import Definitions.hex_da.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_BlockDiagonalPreservesFormIff
import Theorems.hex_10.hex_d4.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_nilpotentMap_add
import Theorems.hex_6d.hex_a8.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_sB_cond_k
import Theorems.hex_c1.hex_80.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_continuous_sB_k
import Theorems.hex_3b.hex_74.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_inFrame_sM__k_b9d3bbef8f77
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e2.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_apply
import Theorems.hex_f0.hex_d7.Thm_PositivityTheory_SiegelWeilFormula_KAway_inFrame_inj_k
import Theorems.hex_2f.hex_3d.Thm_PositivityTheory_SiegelWeilFormula_kfour_isNMap_nbE
import Theorems.hex_c6.hex_25.Thm_PositivityTheory_SiegelWeilFormula_kfour_nb_continuous
import Theorems.hex_43.hex_7d.Thm_PositivityTheory_SiegelWeilFormula_kunf_mem_nA_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ}
variable {R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d} {L : _root_.PositivityTheory.SiegelWeilFormula.LD_k d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution : Continuous (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.sM_k R L) := by
  have hσ := _root_.PositivityTheory.SiegelWeilFormula.Act.C5.nilpotentMap_add d
  have hb := d.ok.frame
  have hnb := kfour.isNMap_nbE hσ hb
  have hmem : ∀ b, _root_.PositivityTheory.SiegelWeilFormula.Act.C5.sB_k R L b ∈ nA σ d.Y d.b := fun b => (kfour.mem_nA_iff hσ R.hε _).2 (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.sB_cond_k b)
  have e : _root_.PositivityTheory.SiegelWeilFormula.Act.C5.sM_k R L = fun b => kfour.nbE σ d.Y d.b ⟨_root_.PositivityTheory.SiegelWeilFormula.Act.C5.sB_k R L b, hmem b⟩ := by
    funext b
    apply _root_.PositivityTheory.SiegelWeilFormula.KAway.inFrame_inj_k d
    rw [_root_.PositivityTheory.SiegelWeilFormula.Act.C5.inFrame_sM'_k, hnb]
    rfl
  rw [e]
  exact (kfour.nb_continuous hσ hb hnb).comp (_root_.PositivityTheory.SiegelWeilFormula.Act.C5.continuous_sB_k.subtype_mk _)
end PositivityTheory.SiegelWeilFormula.Act.C5
