-- Prove2me | Theorems.hex_03.hex_3a.Thm_RecursionToBound_stepC_polyT
-- name    : RecursionToBound.stepC_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:57:45.62812+00:00
-- url     : https://prove2.me/theorems/033a81c3-601c-46dd-876d-8fc3d650a081
-- title:
--   Recursion To Bound: step C poly T
-- statement:
--   The two children of a node of the tree of the sparsification with the thresholds for k and ε are
--   polynomial-time jointly in k, r and the node, if k and 2^k are given in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Thresholds.lean#L107-L113
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Cert/Thresholds.lean#L107-L113

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d7.hex_a1.Def_RecursionToBound_Cert_Numbers
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Definitions.hex_30.hex_c5.Def_StepSparsify_CertThCal
import Definitions.hex_8a.hex_8d.Def_UniformInK_Cert_Sparsify
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_4d.hex_c8.Def_RecursionToBound_Cert_Thresholds
set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Sparsify WidthK.Prog CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Cert UniformInK UniformInK.CertSparsify SparsificationLemma
variable {α : Type} [Enc α]

theorem RecursionToBound.stepC_polyT {k : α → ℕ} {r : α → ℕ × ℕ} {x : α → CNode} (hk : Unary k) (h2 : Unary fun a => 2 ^ k a) (hr : PolyT r) (hx : PolyT x) :
    PolyT fun a => stepC (thresholds (k a) (r a)) (k a) (x a) := by sorry
