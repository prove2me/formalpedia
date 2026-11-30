-- Prove2me | Theorems.hex_0f.hex_be.Thm_VariableBound_Net_CertNet_tst_polyT
-- name    : VariableBound.Net.CertNet.tst_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T23:10:57.514225+00:00
-- url     : https://prove2.me/theorems/0fbee600-c205-47be-901a-3c4231d58e56
-- title:
--   Cert Net: tst poly T
-- statement:
--   The list of the objects of a kind with a given test is polynomial-time, for g in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/CertNet.lean#L80-L82
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/CertNet.lean#L80-L82

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_3e.hex_f5.Def_VariableBound_Net_CertNet
import Theorems.hex_9f.hex_86.Thm_PaddedDescent_F_Mark_Cert_tst_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.tst_polyT


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.CertNet
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.ParityChecks.CertLib
open PaddedDescent.F.Mark (qv)
variable {α : Type} [Enc α]

theorem VariableBound.Net.CertNet.tst_polyT {g n a b κ : α → ℕ} {D : α → Dat} (hg : Unary g) (hn : PolyT n) (hD : PolyT D) (ha : PolyT a) (hb : PolyT b) (hκ : PolyT κ) :
    PolyT fun x => tst (g x) (n x) (D x) (a x) (b x) (κ x) := by sorry
