-- Prove2me | Theorems.hex_23.hex_fb.Thm_Eight_stAlg_of
-- name    : Eight.stAlg_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:26:05.404344+00:00
-- url     : https://prove2.me/theorems/23fba7fa-5be1-4a9b-b50e-b15d9b77f885
-- title:
--   Eight: st Alg of
-- statement:
--   The interface statement `CircuitLowerBound.StAlg`, from a procedure for #3-SAT that is a
--   parameter and the statements on the formula, on circuits as data, on the schedule and on the last
--   place of a chain.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/ENP.lean#L81-L115
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/ENP.lean#L81-L115

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_76.hex_73.Def_CircuitLowerBoundStatement
import Definitions.hex_1b.hex_2e.Def_CircuitLowerBoundInfinitelyOftenStatement
import Definitions.hex_52.hex_7a.Def_PaperSentencesStatement
import Definitions.hex_86.hex_2d.Def_Eight_Cor_Defs
import Definitions.hex_65.hex_0a.Def_Eight_Level_End
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Definitions.hex_72.hex_33.Def_KSatStatement
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Definitions.hex_df.hex_93.Def_WidthK_Top_EndLemmas
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_59.hex_b5.Def_SparsifyWidthK_DefsProg
import Definitions.hex_d5.hex_4e.Def_StepMachines_Prog_BruteE
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_cd.hex_25.Def_StepMachines_Math_RebalanceArith
import Definitions.hex_a0.hex_b0.Def_StepMachines_Prog_GridLoop
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_c1.hex_21.Def_NetworkStatements
import Mathlib.Algebra.Polynomial.Coeff
import Definitions.hex_86.hex_b4.Def_ToTuring_Poly_Spec
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_cc.hex_b3.Def_ToTuring_Poly_GridSide
import Definitions.hex_3e.hex_d1.Def_ToTuring_Poly_Count
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_af.hex_5b.Def_CircuitLowerBound_Closed
import Definitions.hex_63.hex_47.Def_CircuitLowerBound_Inf
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Mathlib.Tactic
import Definitions.hex_c8.hex_1b.Def_Eight_Cor_ENP
set_option autoImplicit false
section
section
open Eight
open ENP Groundwork Turing CircuitLowerBound

theorem Eight.stAlg_of (hEng : StEngine) (h1 : StForm) (h2 : StNorm) (h3 : StCertSched) (h4 : StFlip) : StAlg := by sorry
