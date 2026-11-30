-- Prove2me | Theorems.hex_48.hex_51.Thm_PaddedDescent_F_CertNet_zAt2
-- name    : PaddedDescent.F.CertNet.zAt2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:18:34.14165+00:00
-- url     : https://prove2.me/theorems/48513089-b7b2-4287-8996-9e42655b79ea
-- title:
--   Cert Net: z At2
-- statement:
--   The Cert Net construction uses the z At2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/CertNet.lean#L60-L63
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/CertNet.lean#L60-L63

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.CertNet
open Groundwork Groundwork.Prog Groundwork.Prog.NetE PaddedDescent.F
variable {α β γ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc ε]
variable {C : Type} [Enc C] {Np : PNet C}
variable (h : KeepsU Np)
include h

theorem PaddedDescent.F.CertNet.zAt2 {K g x G a : α → ℕ} {c : α → C} {z : α → List Bool} (hK : PolyT K) (hg : Unary g) (hc : PolyT c)
    (hx : PolyT x) (hG : PolyT G) (hz : PolyT z) (ha : PolyT a) :
    PolyT fun t => zAt (K t) (g t) Np (c t) (x t) (G t) (z t) (a t) := by sorry
