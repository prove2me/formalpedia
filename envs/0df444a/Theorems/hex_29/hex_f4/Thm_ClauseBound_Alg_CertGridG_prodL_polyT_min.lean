-- Prove2me | Theorems.hex_29.hex_f4.Thm_ClauseBound_Alg_CertGridG_prodL_polyT_min
-- name    : ClauseBound.Alg.CertGridG.prodL_polyT_min
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:15:47.277601+00:00
-- url     : https://prove2.me/theorems/29f4d239-8d21-4424-a059-983102bd8f96
-- title:
--   Cert Grid G: prod L poly T min
-- statement:
--   A product over j < n is polynomial-time if its factors are for indices given in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertGridG.lean#L93-L95
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertGridG.lean#L93-L95

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_fb.hex_b4.Def_PaddedDescent_F_CertGrid
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
import Definitions.hex_c2.hex_c4.Def_ToTuring_Poly_Words
import Definitions.hex_1d.hex_27.Def_ClauseBound_Alg_CertGridG
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.CertGridG
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F
variable {α : Type} [Enc α]

theorem ClauseBound.Alg.CertGridG.prodL_polyT_min {n : α → ℕ} {f : α → ℕ → ℤ} (hn : Unary n) (hf : PolyT fun p : α × ℕ => f p.1 (min p.2 (n p.1))) :
    PolyT fun x => prodL (n x) (f x) := by sorry
