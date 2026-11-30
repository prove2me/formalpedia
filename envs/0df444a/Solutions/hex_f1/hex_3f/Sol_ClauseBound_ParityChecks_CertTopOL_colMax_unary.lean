-- Prove2me | solution 1 for ClauseBound.ParityChecks.CertTopOL.colMax_unary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:05:09.069904+00:00
-- url     : https://prove2.me/submissions/6c993002-684e-4ba7-ae65-e4bcd505c90f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_0a.Def_ClauseBound_ParityChecks_TopDefs
import Definitions.hex_eb.hex_82.Def_ClauseBound_TopN_Cert
import Definitions.hex_c2.hex_31.Def_ClauseBound_Inst_RecArith
import Definitions.hex_9a.hex_03.Def_ClauseBound_ParityChecks_CertTopOL
import Theorems.hex_a4.hex_c0.Thm_ClauseBound_ParityChecks_CertTopOL_clog_unary
import Theorems.hex_c4.hex_99.Thm_ClauseBound_ParityChecks_CertTopOL_LD_unary
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.mul



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertTopOL
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop PaddedDescent.F.CertEval CountKSatRate CountKSatRate.Cert ClauseBound.Alg ClauseBound.Alg.CertTop
open ClauseBound.TopN ClauseBound.TopN.Cert ClauseBound.ParityChecks
variable {α : Type} [Enc α]
variable {K n s D : α → ℕ}
namespace ClauseBound.ParityChecks.CertTopOL
theorem _root_.solution (hn : Unary n) (hD : Unary D) : Unary fun x => colMax (n x) (D x) := by
  unfold colMax
  exact ((clog_unary (((Unary.const 16).mul hD).mul hn)).add ((Unary.const 18).mul (LD_unary hD))).add (Unary.const 2)
end ClauseBound.ParityChecks.CertTopOL
