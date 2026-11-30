-- Prove2me | Theorems.hex_3e.hex_23.Thm_PaddedDescent_F_Mark_Cert_mW_polyT
-- name    : PaddedDescent.F.Mark.Cert.mW_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:28:13.089137+00:00
-- url     : https://prove2.me/theorems/3e2399a6-4a8c-475c-bdee-0c4ab2de03cc
-- title:
--   Cert: m W poly T
-- statement:
--   The weight of a state word at a node is polynomial-time, with g and n in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/CertMark.lean#L202-L206
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/CertMark.lean#L202-L206

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Mark.Cert
open Groundwork Groundwork.Prog Groundwork.Grid
variable {α : Type} [Enc α]

theorem PaddedDescent.F.Mark.Cert.mW_polyT {g n y a : α → ℕ} {Ls : α → List Fml} {z : α → List Bool} (hg : Unary g) (hn : Unary n) (hL : PolyT Ls)
    (hy : PolyT y) (ha : PolyT a) (hz : PolyT z) : PolyT fun x => mW (g x) (n x) (Ls x) (y x) (a x) (z x) := by sorry
