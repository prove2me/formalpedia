-- Prove2me | solution 1 for PositivityTheory.ThKCT.ct_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:03:50.264753+00:00
-- url     : https://prove2.me/submissions/a1bddd96-dd40-4931-94c1-94821dacce26

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_7f.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_Leaves
import Definitions.hex_d0.hex_77.Def_Development_WeilBound_ThetaLifts_SmallCones_GenSmallOf
import Definitions.hex_f6.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_Kernel
import Definitions.hex_37.hex_4d.Def_Development_WeilBound_ThetaLifts_SmallCones_MixABOf
import Definitions.hex_08.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_TwoExp
import Definitions.hex_0a.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceSummable
import Definitions.hex_66.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_NormLeSum
import Definitions.hex_ef.hex_6f.Def_Development_WeilBound_ThetaLifts_SmallCones_LineInt
import Definitions.hex_8d.hex_fc.Def_Development_WeilBound_ThetaLifts_SmallCones_SchInt
import Definitions.hex_7a.hex_b1.Def_Development_WeilBound_ThetaLifts_SmallCones_TateAbs
import Definitions.hex_b1.hex_3f.Def_Development_WeilBound_ThetaLifts_SmallCones_IntegrableProdOfBound
import Definitions.hex_ec.hex_51.Def_Development_WeilBound_ThetaLifts_SmallCones_Unfold
import Definitions.hex_26.hex_6a.Def_Development_WeilBound_ThetaLifts_SmallCones_UnipEx
import Definitions.hex_20.hex_ac.Def_Development_WeilBound_ThetaLifts_SmallCones_StabDec
import Definitions.hex_93.hex_db.Def_Development_WeilBound_ThetaLifts_SmallCones_WittOf
import Definitions.hex_0e.hex_7c.Def_Development_WeilBound_ThetaLifts_SmallCones_SplitLatMap
import Definitions.hex_06.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_IwaExOf
import Definitions.hex_1c.hex_e0.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinDataOf
import Definitions.hex_0f.hex_a6.Def_Development_WeilBound_ThetaLifts_SmallCones_SoStab
import Definitions.hex_8a.hex_ee.Def_Development_WeilBound_ThetaLifts_SmallCones_FormSwapZero
import Definitions.hex_f5.hex_cd.Def_Development_WeilBound_ThetaLifts_SmallCones_LinExOf
import Definitions.hex_65.hex_15.Def_Development_WeilBound_ThetaLifts_SmallCones_SoZero
import Definitions.hex_1e.hex_c0.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaExp
import Theorems.hex_47.hex_32.Thm_PositivityTheory_ThKCT_Ext_kernel
import Theorems.hex_92.hex_71.Thm_PositivityTheory_ThKCT_Ext_genAniso
import Theorems.hex_4f.hex_f1.Thm_PositivityTheory_ThKCT_Ext_genBig
import Theorems.hex_14.hex_6d.Thm_PositivityTheory_ThKCT_Ext_genSmall
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_UnitarySwap_SelfDual_pair
import Theorems.hex_97.hex_09.Thm_PositivityTheory_ThKCT_Fr_IsFr_stab
import Theorems.hex_4c.hex_61.Thm_PositivityTheory_ThKCT_ctBigCone_of
import Theorems.hex_88.hex_58.Thm_PositivityTheory_ThKCT_ctBigZero_of
import Theorems.hex_82.hex_c7.Thm_PositivityTheory_ThKCT_ctSmallCone_of
import Theorems.hex_fc.hex_2a.Thm_PositivityTheory_ThKCT_ctSmallZero_of
import Theorems.hex_2b.hex_01.Thm_PositivityTheory_ThKCT_iwaEx_of
import Theorems.hex_11.hex_c7.Thm_PositivityTheory_ThKCT_kFinData_of
import Theorems.hex_18.hex_4a.Thm_PositivityTheory_ThKCT_low_of
import Theorems.hex_10.hex_49.Thm_PositivityTheory_ThKCT_splitEx_of
import Theorems.hex_00.hex_22.Thm_PositivityTheory_ThKCT_unipEx_of
import Theorems.hex_fb.hex_f6.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_stab
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKCT
theorem _root_.solution (h : Ext) : CTKernel ∧ SplitEx ∧ CTBigZero ∧ CTSmallZero ∧ CTBigCone ∧ CTSmallCone :=
  have k := kFinData_of h.stab
  have i := iwaEx_of h.stab
  ⟨h.kernel, splitEx_of h.genBig h.genSmall h.genAniso k h.stab i h.pair h.plane h.evCone h.evZero unipEx_of low_of h.triple,
    ctBigZero_of h.genBig h.genAniso k h.stab i h.pair h.plane h.evCone unipEx_of h.triple,
    ctSmallZero_of h.genAniso k h.stab h.triple, ctBigCone_of h.genBig k i h.pair h.evZero unipEx_of h.triple,
    ctSmallCone_of h.genSmall k i h.pair h.evZero unipEx_of h.triple⟩
end PositivityTheory.ThKCT
