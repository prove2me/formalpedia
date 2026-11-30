-- Prove2me | Theorems.hex_00.hex_f6.Thm_ClauseBound_Alg_CertTop_locals_polyT3
-- name    : ClauseBound.Alg.CertTop.locals_polyT3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:42:08.429653+00:00
-- url     : https://prove2.me/theorems/00f6aad1-6d60-45fe-a16c-e810848ca3a5
-- title:
--   Cert Top: locals poly T3
-- statement:
--   The list of the slots of a group, jointly in g, k in unary and the formula.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L56-L59
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L56-L59

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_bc.Def_ClauseBound_Alg_Top
import Definitions.hex_36.hex_cf.Def_ClauseBound_Alg_CertCount
import Definitions.hex_b8.hex_d4.Def_PaddedDescent_BrutePad
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.CertTop
open Groundwork Groundwork.Prog Groundwork.Prog.Count PaddedDescent PaddedDescent.F ClauseBound.Alg.CertCount CountKSat CountKSat.Poly
variable {α : Type} [Enc α]

theorem ClauseBound.Alg.CertTop.locals_polyT3 {g k : α → ℕ} {φ : α → Fml} (hg : PolyT g) (hk : Unary k) (hφ : PolyT φ) :
    PolyT fun x => locals (g x) (k x) (φ x) := by sorry
