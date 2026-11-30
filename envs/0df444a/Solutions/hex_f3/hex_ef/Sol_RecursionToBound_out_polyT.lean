-- Prove2me | solution 1 for RecursionToBound.out_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:26:21.727311+00:00
-- url     : https://prove2.me/submissions/0540957a-22b9-4ff2-9ec9-57a30c90093f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e4.hex_6f.Def_RecursionToBound_Cert_Exponent
import Definitions.hex_60.hex_fc.Def_VariableBound_MainPrinted
import Definitions.hex_aa.hex_8e.Def_StepSparsify_CertWalk
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_70.hex_c2.Def_RecursionToBound_Cert_Top
import Theorems.hex_45.hex_29.Thm_ClauseBound_ParityChecks_CertLib_QU_comp
import Theorems.hex_5f.hex_d3.Thm_ClauseBound_ParityChecks_CertOL_CU_comp
import Theorems.hex_d0.hex_b6.Thm_CountKSatRate_Cert_leafM_polyT
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.dedup



set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Cert ClauseBound.Alg UniformInK VariableBound SparsificationLemma
variable {α : Type} [Enc α]
namespace RecursionToBound
theorem _root_.solution {x : α → CNode} (hx : PolyT x) : PolyT fun a => out (x a) := by
  unfold out
  exact PolyT.dedup (PolyT.comp leafM_polyT hx)
end RecursionToBound
