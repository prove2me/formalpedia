-- Prove2me | Theorems.hex_22.hex_5c.Thm_ClauseBound_Alg_CertTop_maxFour_polyT
-- name    : ClauseBound.Alg.CertTop.maxFour_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:40:50.909536+00:00
-- url     : https://prove2.me/theorems/225c2eec-15fc-4c68-afd3-e036f5f511b8
-- title:
--   Cert Top: max Four poly T
-- statement:
--   The largest of the four exponents of the top level is polynomial-time in the numbers K, P, λ and
--   the exponent v of the solver.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L138-L142
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L138-L142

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

theorem ClauseBound.Alg.CertTop.maxFour_polyT {K P L v : α → ℕ} (hK : PolyT K) (hP : PolyT P) (hL : PolyT L) (hv : PolyT v) :
    PolyT fun x => max (max (3 * K x ^ 8 * Nat.size (K x)) (P x * (2 * (3 * K x ^ 8) / K x + 1))) (max ((K x - 1) * L x) (v x)) := by sorry
