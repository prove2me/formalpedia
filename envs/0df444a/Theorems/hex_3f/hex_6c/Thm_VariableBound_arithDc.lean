-- Prove2me | Theorems.hex_3f.hex_6c.Thm_VariableBound_arithDc
-- name    : VariableBound.arithDc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:14:23.113594+00:00
-- url     : https://prove2.me/theorems/3f6c58c4-e670-4931-bc15-e0d54c1519ce
-- title:
--   Variable Bound: arith Dc
-- statement:
--   Steps 4 and 5: the exponent of a plan, or n if there is none, is at most A·k²·n·e_l·(s+1), or
--   ⌊log₂ n⌋ < B·k²; under the hypotheses on the solver and on s(l) listed at `StArithD`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/MainPrinted.lean#L76-L76
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/MainPrinted.lean#L76-L76

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_58.Def_UniformInKStatement
import Definitions.hex_6b.hex_87.Def_VariableBound_Printed_TiedDefs
import Definitions.hex_c4.hex_e6.Def_UniformInK_Top_Defs
import Definitions.hex_66.hex_13.Def_VariableBound_Printed_Tied
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_e3.hex_d1.Def_VariableBound_Paper_Decide
import Definitions.hex_75.hex_35.Def_VariableBound_Top_Time
import Definitions.hex_71.hex_88.Def_VariableBound_Top_Defs
import Definitions.hex_dd.hex_d7.Def_VariableBound_StepParity
import Definitions.hex_25.hex_b1.Def_VariableBound_Family_Main
import Definitions.hex_14.hex_0e.Def_VariableBound_Field_Family
import Definitions.hex_e7.hex_a5.Def_VariableBound_Field_Cert
import Definitions.hex_72.hex_7e.Def_VariableBound_Params_Spec
import Definitions.hex_30.hex_2f.Def_VariableBound_Params_Ineq
import Definitions.hex_81.hex_52.Def_VariableBound_Params_Cert
import Definitions.hex_61.hex_eb.Def_VariableBound_Search_Correct
import Definitions.hex_22.hex_68.Def_VariableBound_Search_Cert
import Definitions.hex_d8.hex_ad.Def_VariableBound_Net_Main
import Definitions.hex_e2.hex_3d.Def_VariableBound_Count_Correct
import Definitions.hex_8f.hex_78.Def_VariableBound_Count_Cert
import Definitions.hex_1d.hex_3e.Def_VariableBound_Top_Budget
import Definitions.hex_2e.hex_91.Def_VariableBound_Top_Correct
import Definitions.hex_a9.hex_db.Def_VariableBound_Top_CorrectB
import Definitions.hex_4a.hex_54.Def_VariableBound_Top_Arith
import Definitions.hex_bb.hex_a8.Def_VariableBound_Cert_Top
import Definitions.hex_6e.hex_96.Def_UniformInK_Top_Correct
import Definitions.hex_86.hex_05.Def_UniformInK_Top_CorrectB
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_3f.hex_52.Def_UniformInK_Top_Budget
import Definitions.hex_50.hex_3e.Def_UniformInK_Tree_Tree
import Definitions.hex_bf.hex_9a.Def_UniformInK_Tree_Defs
import Definitions.hex_61.hex_1f.Def_UniformInK_Tree_Stack
import Definitions.hex_10.hex_b5.Def_UniformInK_Spars_Main
import Definitions.hex_36.hex_9f.Def_UniformInK_Cert_Walk
import Definitions.hex_d2.hex_cd.Def_ClauseBound_MainBoth
import Definitions.hex_da.hex_63.Def_ClauseBound_Both_TimeM
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_60.hex_fc.Def_VariableBound_MainPrinted
set_option autoImplicit false
section
section
open VariableBound
open Groundwork PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.Both ClauseBound.ParityChecks UniformInK VariableBound.Decide

theorem VariableBound.arithDc : StArithD := by sorry
