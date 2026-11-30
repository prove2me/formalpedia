-- Prove2me | Theorems.hex_07.hex_93.Thm_CountKSatRate_Cert_polyT_roundS
-- name    : CountKSatRate.Cert.polyT_roundS
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:40:56.794862+00:00
-- url     : https://prove2.me/theorems/07937da8-9a2b-4793-9aff-3906c682c49e
-- title:
--   Cert: poly T round S
-- statement:
--   One round of the walk that adds up is polynomial-time, for a step function and a value function
--   that may depend on the context.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSatRate/Cert.lean#L54-L57
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSatRate/Cert.lean#L54-L57

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_3b.Def_CountKSatRate_Interfaces
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_b5.hex_0e.Def_PaddedDescent_F_CertA
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_92.hex_6d.Def_PaddedDescent_F_CertSide
import Definitions.hex_fb.hex_b4.Def_PaddedDescent_F_CertGrid
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
set_option autoImplicit false
section
section
open CountKSatRate
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop
open WidthK (theta)
open CountKSatRate.Cert
variable {α σ : Type} [Enc α]

theorem CountKSatRate.Cert.polyT_roundS [Enc σ] {step : α → σ → Option (σ × σ)} {val : α → σ → ℕ} {st : α → List σ × ℕ}
    (h1 : PolyT fun p : α × σ => step p.1 p.2) (h2 : PolyT fun p : α × σ => val p.1 p.2) (h3 : PolyT st) :
    PolyT fun x => roundS (step x) (val x) (st x) := by sorry
