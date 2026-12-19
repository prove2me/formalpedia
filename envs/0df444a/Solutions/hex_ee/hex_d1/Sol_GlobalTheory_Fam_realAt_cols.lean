-- Prove2me | solution 1 for GlobalTheory.Fam.realAt_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T06:57:16.723928+00:00
-- url     : https://prove2.me/submissions/943871f0-09e6-4c26-b629-7e9f46ade038

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_04.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterMatchesWitnessStatement
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistCharacterMatchesWitnessStatement
import Definitions.hex_16.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlacesMatchWitnessStatement
import Definitions.hex_7d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelTrueOfWitnessStatement
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealDataOfWitnessStatement
import Definitions.hex_45.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelMatchOfWitnessStatement
import Definitions.hex_f8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharactersMatchBundle
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_ad.hex_3a.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_eq
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_14.hex_81.Thm_GlobalTheory_T_chrEq_mu0_of_bWit
import Theorems.hex_bb.hex_b5.Thm_GlobalTheory_T_level_match_of_witness
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_T_level_true_of_witness
import Theorems.hex_72.hex_04.Thm_GlobalTheory_T_real_data_of_witness
import Theorems.hex_e1.hex_ad.Thm_GlobalTheory_T_twist_character_matches_witness
import Theorems.hex_90.hex_80.Thm_GlobalTheory_T_twist_places_match_witness
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_54.hex_b7.Thm_PI_SqfDivDeg_W_pt
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
import Theorems.hex_44.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_pt
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Fam
theorem _root_.solution : ∀ {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Bl.Prm hL} {K : Ctx} (q : Bl.WPt p.s K) {c : ℝ} (b : Bundle (q.w.D q.Z) q.O c), Bl.BWit q b → (∀ j : Fin q.B.R.m, Formalism.IndefR.Links.ChrEq ((pk (packB b)).mu0 ((j : ℕ) + 1)) (q.w.I.C.mu0 j)) ∧ (∀ t, Formalism.IndefR.Links.ChrEq ((pk (packB b)).xi t) (q.w.I.xi (b.P.I.tup t))) ∧ (∀ t PP, PP ∈ (pk (packB b)).Q t ↔ PP ∈ Formalism.L2.Col.QE q.w.I.sel (q.w.I.tup (b.P.I.tup t) : Formalism.L2.DIV.Chr q.B.fields.F q.B.fields.E q.B.fields.K)) ∧ LevTrue (packB b) ∧ Nonempty (Formalism.IndefR.RealRec b.B.Q) ∧ Formalism.IndefR.RealPins b.B.Q ∧ (∃ s, b.P.A3.fam3.Ok3 s) ∧ GlobalTheory.Core.Mi.IdE b.S.X ∧ ∀ u, Formalism.L2.SG.ColDict.LevelMatch b.S.X (b.S.tr u) b.S.Y.hK := by
  intro hL p K q c b hw
  refine ⟨GlobalTheory.T.chrEq_mu0_of_bWit q b hw, GlobalTheory.T.twist_character_matches_witness q b hw, GlobalTheory.T.twist_places_match_witness q b hw, GlobalTheory.T.level_true_of_witness q b hw, ?_,
    GlobalTheory.T.real_data_of_witness q b hw, ⟨1, b.C.ok1⟩, (GlobalTheory.T.level_match_of_witness q b hw).1, (GlobalTheory.T.level_match_of_witness q b hw).2⟩
  obtain ⟨x, a, ax, y, recPin, s, pt, sx, eF, cW, d3b, side, colPins⟩ := hw
  show (fun k : Bl.RPk b.R b.S => Nonempty (Formalism.IndefR.RealRec k.B.Q)) (Bl.rpkB b)
  rw [y.eq]
  exact ⟨R3.realRecOf y.r⟩
end GlobalTheory.Fam
