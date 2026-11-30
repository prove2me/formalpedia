-- Prove2me | solution 1 for Sat3.inRateTM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:10:58.763787+00:00
-- url     : https://prove2.me/submissions/53fe94d2-855f-4a77-8d92-619dd438b44a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_49.Def_ThreeSatRateStatement
import Definitions.hex_36.hex_bf.Def_PaddedDescent_RateLemmas
import Definitions.hex_bf.hex_57.Def_PaddedDescent_Reduce
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_61.hex_b9.Def_PaddedDescent_F_RebalF
import Definitions.hex_dd.hex_0a.Def_PaddedDescent_F_Expand
import Definitions.hex_d2.hex_21.Def_PaddedDescent_F_Descend
import Definitions.hex_5e.hex_46.Def_PaddedDescent_F_MarkSums
import Definitions.hex_2d.hex_24.Def_PaddedDescent_F_MarkLayers
import Definitions.hex_76.hex_fb.Def_PaddedDescent_F_MarkCode
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Definitions.hex_87.hex_e3.Def_PaddedDescent_F_MarkPi
import Definitions.hex_94.hex_d5.Def_PaddedDescent_F_MarkSum
import Definitions.hex_0b.hex_18.Def_PaddedDescent_F_MarkSize
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Definitions.hex_1c.hex_35.Def_PaddedDescent_F_ArithSched
import Definitions.hex_b2.hex_24.Def_PaddedDescent_F_ArithA
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_92.hex_6d.Def_PaddedDescent_F_CertSide
import Definitions.hex_fb.hex_b4.Def_PaddedDescent_F_CertGrid
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_b5.hex_0e.Def_PaddedDescent_F_CertA
import Definitions.hex_87.hex_0b.Def_PaddedDescent_Main
import Theorems.hex_c3.hex_03.Thm_PaddedDescent_F_CertGrid_certBrute
import Theorems.hex_58.hex_63.Thm_PaddedDescent_F_CertGrid_certExpand
import Theorems.hex_1f.hex_2d.Thm_PaddedDescent_F_CertTop_certA
import Theorems.hex_13.hex_ff.Thm_PaddedDescent_F_Eval_stCountM
import Theorems.hex_82.hex_3a.Thm_PaddedDescent_F_Eval_stEval
import Theorems.hex_38.hex_9d.Thm_PaddedDescent_F_Eval_stValF
import Theorems.hex_7f.hex_d0.Thm_PaddedDescent_F_Expand_stE
import Theorems.hex_86.hex_d2.Thm_PaddedDescent_F_Mark_Pi_stPiSum
import Theorems.hex_27.hex_bf.Thm_PaddedDescent_F_Mark_Prof_stProfSum
import Theorems.hex_69.hex_3c.Thm_PaddedDescent_F_Mark_Sum_stMarkSum
import Theorems.hex_11.hex_f3.Thm_PaddedDescent_F_Mark_Val_stMarkPresents
import Theorems.hex_53.hex_34.Thm_PaddedDescent_F_Mark_Val_stMarkVal
import Theorems.hex_1a.hex_db.Thm_PaddedDescent_F_RebalF_stR
import Theorems.hex_89.hex_15.Thm_PaddedDescent_F_Table_stT3b
import Theorems.hex_d5.hex_0e.Thm_PaddedDescent_F_Top_correct
import Theorems.hex_fa.hex_85.Thm_PaddedDescent_F_certAdm
import Theorems.hex_3d.hex_61.Thm_PaddedDescent_F_certDescend
import Theorems.hex_df.hex_b9.Thm_PaddedDescent_F_certMark
import Theorems.hex_17.hex_ee.Thm_PaddedDescent_F_certRebal
import Theorems.hex_3d.hex_28.Thm_PaddedDescent_F_certRebalG
import Theorems.hex_b0.hex_74.Thm_PaddedDescent_F_stA
import Theorems.hex_98.hex_5c.Thm_PaddedDescent_F_stAW
import Theorems.hex_a3.hex_b9.Thm_PaddedDescent_F_stCertSide
import Theorems.hex_1f.hex_ae.Thm_PaddedDescent_F_stD
import Theorems.hex_8e.hex_bf.Thm_PaddedDescent_F_stEncInj
import Theorems.hex_2e.hex_e3.Thm_PaddedDescent_F_stEncLen
import Theorems.hex_7f.hex_a9.Thm_PaddedDescent_F_stLayersE
import Theorems.hex_04.hex_3e.Thm_PaddedDescent_F_stLeaf
import Theorems.hex_27.hex_78.Thm_PaddedDescent_F_stMarkSized
import Theorems.hex_0e.hex_20.Thm_PaddedDescent_F_stSched
import Theorems.hex_23.hex_5c.Thm_PaddedDescent_inRateTM_of_algorithm
import Theorems.hex_87.hex_a3.Thm_PaddedDescent_two_pow_s0K_le


set_option autoImplicit false
section
open Sat3
open PaddedDescent PaddedDescent.F
namespace Sat3
theorem _root_.solution : InRateTM (3 / 19) :=
  inRateTM_of_algorithm (C0K 3) (s0K 3) (two_pow_s0K_le 3)
    (CertTop.certA certRebal (certDescend (CertGrid.certExpand certRebalG stCertSide)) CertGrid.certBrute certMark certAdm)
    (Top.correct
      (Eval.stCountM
        (Eval.stEval (Eval.stValF RebalF.stR (stD Table.stT3b Expand.stE)) Mark.Val.stMarkPresents
          (Mark.Sum.stMarkSum (Mark.Val.stMarkVal stEncLen stEncInj) Mark.Prof.stProfSum Mark.Pi.stPiSum) stMarkSized)
        stLayersE)
      stLeaf stSched stA stAW)
end Sat3
