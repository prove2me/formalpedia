-- Prove2me | Theorems.hex_3e.hex_7d.Thm_Eight_SecCrossing_Cert_ccol_unary
-- name    : Eight.SecCrossing_Cert.ccol_unary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:56:21.865419+00:00
-- url     : https://prove2.me/theorems/3e7d2b04-8b5c-4e92-8f87-f4f4e850a5a5
-- title:
--   Sec Crossing Cert: ccol unary
-- statement:
--   c_i^col = min{2λ, 7t − 3i} is given in unary, for λ in unary; i may be in binary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Cert.lean#L225-L228
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Cert.lean#L225-L228

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e1.hex_af.Def_Eight_SecCrossing_PolyDefs
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Definitions.hex_44.hex_1f.Def_SingleBitPieces_SecCrossing_PolyA
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
set_option autoImplicit false
section
section
open Eight
open Groundwork PaddedDescent.F ClauseBound.Alg SingleBitPieces.SecCrossing_PolyA
open Eight.SecCrossing_Cert
variable {α : Type} [Enc α]

theorem Eight.SecCrossing_Cert.ccol_unary {lam i : α → ℕ} (hl : Unary lam) (hi : PolyT i) : Unary fun x => ccol (lam x) (i x) := by sorry
