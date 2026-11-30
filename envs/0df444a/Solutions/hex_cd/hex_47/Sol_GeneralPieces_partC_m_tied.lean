-- Prove2me | solution 1 for GeneralPieces.partC_m_tied
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:57:42.130264+00:00
-- url     : https://prove2.me/submissions/9b410343-937f-448a-b615-8bcf3c7a6017

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Definitions.hex_b9.hex_ca.Def_GeneralPieces_Rec_PartB
import Definitions.hex_a2.hex_d0.Def_GeneralPieces_Rec_Seq
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_fc.hex_1b.Def_GeneralPieces_Num_PartD
import Definitions.hex_78.hex_e3.Def_GeneralPieces_Num_TopDisplay
import Definitions.hex_34.hex_aa.Def_GeneralPieces_DefGenPieces_MayAssume
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_17.hex_9f.Def_GeneralPieces_Top_CaseI
import Definitions.hex_50.hex_87.Def_GeneralPieces_Top_EndM
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_d2.hex_6a.Def_ClauseBound_Alg_NeedC
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Definitions.hex_b8.hex_02.Def_ClauseBound_ParityChecks_EndOL
import Definitions.hex_ba.hex_00.Def_ClauseBound_ParityChecks_TopOL
import Definitions.hex_9a.hex_03.Def_ClauseBound_ParityChecks_CertTopOL
import Definitions.hex_75.hex_db.Def_ClauseBound_ParityChecks_CertOL
import Definitions.hex_46.hex_fa.Def_ClauseBound_ParityChecks_BudgetOL
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Definitions.hex_7c.hex_98.Def_ClauseBound_ParityChecks_Ev
import Definitions.hex_34.hex_0f.Def_ClauseBound_ParityChecks_Count
import Definitions.hex_15.hex_08.Def_ClauseBound_ParityChecks_Shape
import Definitions.hex_49.hex_32.Def_ClauseBound_ParityChecks_Bridge
import Definitions.hex_32.hex_5e.Def_ClauseBound_ParityChecks_ChoiceByPotential
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Definitions.hex_9a.hex_3e.Def_ClauseBound_TopN_Walk
import Definitions.hex_25.hex_0a.Def_ClauseBound_Alg_CertTopNet
import Definitions.hex_76.hex_fb.Def_PaddedDescent_F_MarkCode
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Definitions.hex_0b.hex_18.Def_PaddedDescent_F_MarkSize
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_a3.hex_72.Def_CountKSatRate_Tree
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_a8.hex_ab.Def_CountKSatRate_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Theorems.hex_91.hex_3a.Thm_GeneralPieces_solver_poly
import Theorems.hex_93.hex_b8.Thm_GeneralPieces_K_idx
import Theorems.hex_67.hex_7e.Thm_ClauseBound_Alg_CertTop_stCertM
import Theorems.hex_c0.hex_70.Thm_ClauseBound_Alg_CertTop_stCertSatK
import Theorems.hex_b2.hex_72.Thm_ClauseBound_Alg_Decode_stCertDecM
import Theorems.hex_11.hex_5a.Thm_ClauseBound_Alg_Decode_stDecM
import Theorems.hex_9b.hex_c6.Thm_ClauseBound_Alg_Need_stNeedG
import Theorems.hex_1a.hex_dd.Thm_ClauseBound_Alg_TopVal_stCorrectM
import Theorems.hex_93.hex_a2.Thm_ClauseBound_Alg_TopVal_stSatPresentsK
import Theorems.hex_b8.hex_ed.Thm_ClauseBound_Gen_End_alpha_mem
import Theorems.hex_7a.hex_a3.Thm_ClauseBound_Gen_End_le_rPow
import Theorems.hex_a0.hex_e1.Thm_CountKSatRate_stPaddedW
import Theorems.hex_3e.hex_d6.Thm_CountKSat_ProgC_pick_spec
import Theorems.hex_9b.hex_24.Thm_GeneralPieces_Chain_stChain2
import Theorems.hex_9e.hex_c3.Thm_GeneralPieces_PartAUse_e_le_rPow
import Theorems.hex_c2.hex_20.Thm_GeneralPieces_PartD_alpha_mem
import Theorems.hex_8b.hex_56.Thm_GeneralPieces_TopDisplay_top_arith
import Theorems.hex_c2.hex_b6.Thm_GeneralPieces_Top_stCountG2
import Theorems.hex_f7.hex_02.Thm_GeneralPieces_Top_topM_of_arith
import Theorems.hex_bc.hex_37.Thm_GeneralPieces_pick_spec
import Theorems.hex_66.hex_ed.Thm_GeneralPieces_seq_of_pick
import Theorems.hex_5c.hex_37.Thm_GeneralPieces_solveG2
import Theorems.hex_e1.hex_31.Thm_GeneralPieces_stRate2
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_3d.hex_28.Thm_PaddedDescent_F_certRebalG
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen
namespace GeneralPieces
theorem _root_.solution {P : PiecesF} {ρ : ℝ} {c x₀ : ℕ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1) (hP : Par P ρ c) (hm : P.m = 1) (hKeeps : P.Keeps) (hx : 18 ≤ x₀)
    (hc : c + 5 ≤ 2 ^ x₀) : Tied.PartCm P ρ x₀ := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := pick_spec P x₀
  obtain ⟨C₀, Q, hQ, hpick⟩ := seq_of_pick Chain.stChain2 stRate2 solveG2 Need.stNeedG P ρ c x₀ hρ hρ1 hP hm hx hc (Pick.pick P x₀) hp1 hp2 hp3 hp4
  unfold Tied.PartCm
  rw [← hpick]
  refine Top.topM_of_arith CountKSatRate.stPaddedW (TopVal.stCorrectM Decode.stDecM (Top.stCountG2 TopVal.stSatPresentsK))
    (CertTop.stCertM Decode.stCertDecM CertTop.stCertSatK PaddedDescent.F.certRebalG) (solverOf P) (e ρ x₀) C₀ Q
    ⟨_, fun k m hk hm => TopDisplay.top_arith P ρ x₀ C₀ hρ hx Q hQ k m hk (by rwa [hQ, K_idx] at hm)⟩ (solver_poly P hKeeps) _
    (91 * (3 * x₀ + 6)) (fun m _ => le_rPow (alpha_mem hρ hρ1).2 (by omega) m) fun m _ => ?_
  refine PartAUse.e_le_rPow hρ hρ1 hx ?_
  have h := Q.pick_max (root9 m)
  rwa [hQ, K_idx] at h
end GeneralPieces
