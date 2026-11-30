-- Prove2me | Theorems.hex_17.hex_1f.Thm_ClauseBound_Alg_CertTop_needTopC_polyT
-- name    : ClauseBound.Alg.CertTop.needTopC_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:16:52.867583+00:00
-- url     : https://prove2.me/theorems/171f7d3e-3ec1-495b-8b21-9cfcd8a5ada8
-- title:
--   Cert Top: need Top C poly T
-- statement:
--   The exponent of a pad that suffices at an index, computed under a bound, is polynomial-time
--   jointly in the bound, the index, k and m in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L164-L186
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Alg/CertTop.lean#L164-L186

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
variable {Idx : Type} [Enc Idx] (S : Solver Idx)

theorem ClauseBound.Alg.CertTop.needTopC_polyT (hP : S.Poly) {b : α → U} {i : α → Idx} {k m : α → ℕ} (hb : PolyT b) (hi : PolyT i) (hk : Unary k) (hm : Unary m) :
    PolyT fun x => needTopC S (b x) (i x) (k x) (m x) := by sorry
