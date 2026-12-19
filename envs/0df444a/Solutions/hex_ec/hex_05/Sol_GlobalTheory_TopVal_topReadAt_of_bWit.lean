-- Prove2me | solution 1 for GlobalTheory.TopVal.topReadAt_of_bWit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:44:26.554927+00:00
-- url     : https://prove2.me/submissions/a27ecf40-2a52-48e0-aab1-7b285d10f0bf

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_4f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTopReadingOfSg
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_e2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelGroupReferenceTupleStatement
import Definitions.hex_c2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffTwistedClassStatement
import Definitions.hex_c6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTwistedClassStatement
import Definitions.hex_d4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTopValueWitnessStatement
import Definitions.hex_22.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneFormExistsHeqStatement
import Definitions.hex_28.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopValueVanishingUniformStatement
import Definitions.hex_c3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DecoratedLatticeOfAdelicMatrixEqRowPointStatement
import Definitions.hex_38.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchurScalarLemmaStatement
import Definitions.hex_1e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTopReadingBundle
import Theorems.hex_dc.hex_69.Thm_GlobalTheory_TopVal_exists_j
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_TopVal_reads_pk
import Theorems.hex_76.hex_63.Thm_GlobalTheory_TopVal_levG_one
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_03.hex_e1.Thm_Formalism_L2_SG_Pf_NcVal_TrW_one_mem
import Theorems.hex_c5.hex_be.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_one_mem
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_89.hex_6f.Thm_GlobalTheory_Fam_colsStd_of_bWit
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_df.hex_05.Thm_GlobalTheory_T_exists_top_value_witness
import Theorems.hex_fc.hex_08.Thm_GlobalTheory_T_level_character_twisted_class
import Theorems.hex_98.hex_74.Thm_GlobalTheory_T_level_group_reference_tuple
import Theorems.hex_ce.hex_83.Thm_GlobalTheory_T_mem_level_iff_twisted_class
import Theorems.hex_38.hex_81.Thm_GlobalTheory_T_one_form_exists_heq
import Theorems.hex_51.hex_9f.Thm_GlobalTheory_T_top_value_vanishing_uniform
import Theorems.hex_21.hex_71.Thm_GlobalTheory_T_trueColumn_spaces_standard_in_frameCoords
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_0b.hex_f2.Thm_MassDataMassesW_NRatW_std
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_c0.hex_26.Thm_WlocSk_Grp_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopVal
set_option maxHeartbeats 2000000
namespace GlobalTheory.TopVal
theorem _root_.solution : ∀ {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Bl.Prm hL} {K : Ctx} (q : Bl.WPt p.s K) {c : ℝ} (b : Bundle (q.w.D q.Z) q.O c), Bl.BWit q b → Nonempty (Bl.RXs q.x.what₂) → ∀ u, ∃ j, TopReadAt (packB b) u j 1 := by
  intro hL p K q c b hW ⟨rx⟩ u
  obtain ⟨hOk, ⟨hPins⟩, -, ⟨hC⟩, hTS⟩ := GlobalTheory.Fam.colsStd_of_bWit q b hW
  have hg := (GlobalTheory.T.trueColumn_spaces_standard_in_frameCoords q.w.I hOk hPins q.w.l q.Z).2.1
  obtain ⟨cv, hE, hP⟩ := GlobalTheory.T.exists_top_value_witness q b hW rx.std
  obtain ⟨j, hJ, hV⟩ := exists_j (I := q.w.I) (l := q.w.l) (Z := q.Z) (packB b) hg u cv hE hP (GlobalTheory.T.top_value_vanishing_uniform q b hW)
  refine ⟨j, hJ, one_mem _, fun t => ⟨⟨fun h => GlobalTheory.T.level_group_reference_tuple q b hW u t h,
    fun h => levG_one _ (GlobalTheory.T.mem_level_iff_twisted_class q b hW u t h) (GlobalTheory.T.level_character_twisted_class q b hW u t h)⟩, fun F F' hF => ?_⟩⟩
  obtain ⟨φ, hφ, hR⟩ := GlobalTheory.T.one_form_exists_heq q b hW ⟨rx⟩ t F F' hF
  exact reads_pk (I := q.w.I) (l := q.w.l) (Z := q.Z) (packB b) hOk hC hTS u cv hP j t φ _ hφ (hV t φ _ hφ) _ (hR u)
end GlobalTheory.TopVal
