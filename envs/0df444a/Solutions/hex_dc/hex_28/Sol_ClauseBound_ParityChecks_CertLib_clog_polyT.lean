-- Prove2me | solution 1 for ClauseBound.ParityChecks.CertLib.clog_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T01:43:15.535315+00:00
-- url     : https://prove2.me/submissions/8034a6fd-f138-4116-a4f3-2d7d8523d188

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d3.hex_90.Def_ClauseBound_ParityChecks_RunDefs
import Definitions.hex_1d.hex_27.Def_ClauseBound_Alg_CertGridG
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Theorems.hex_05.hex_60.Thm_ClauseBound_ParityChecks_CertLib_clog_two_eq
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_6f.hex_03.Thm_P2M_Groundwork_PolyT_size__c8c8eb1b342f
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] P2M_Groundwork_PolyT_size__c8c8eb1b342f



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertLib
open Groundwork PaddedDescent.F
variable {α : Type} [Enc α]
namespace ClauseBound.ParityChecks.CertLib
theorem _root_.solution {n : α → ℕ} (hn : PolyT n) : PolyT fun x => Nat.clog 2 (n x) :=
  (PolyT.size' (PolyT.sub hn (PolyT.const 1))).congr fun _ => (clog_two_eq _).symm
end ClauseBound.ParityChecks.CertLib
