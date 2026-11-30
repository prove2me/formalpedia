-- Prove2me | Theorems.hex_1d.hex_8b.Thm_ClauseBound_Alg_CertGridG_tri_unary
-- name    : ClauseBound.Alg.CertGridG.tri_unary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:13:48.003817+00:00
-- url     : https://prove2.me/theorems/1d8be3d8-b184-425c-ad6e-ed1d48f96581
-- title:
--   Cert Grid G: tri unary
-- statement:
--   The number of the pair a < b is given in unary if a and b are.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertGridG.lean#L83-L85
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertGridG.lean#L83-L85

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

theorem ClauseBound.Alg.CertGridG.tri_unary {a b : α → ℕ} (ha : Unary a) (hb : Unary b) : Unary fun x => tri (a x) (b x) := by sorry
