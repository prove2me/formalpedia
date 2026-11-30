-- Prove2me | Theorems.hex_09.hex_8e.Thm_SparsificationLemma_Mach_Cert_polyT_codeFmlP
-- name    : SparsificationLemma.Mach.Cert.polyT_codeFmlP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:03:20.652929+00:00
-- url     : https://prove2.me/theorems/098ecb8e-adfc-4109-8d44-f75747dc391e
-- title:
--   Cert: poly T code Fml P
-- statement:
--   The code of a formula, cut off, is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Cert.lean#L69-L71
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Cert.lean#L69-L71

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_79.hex_93.Def_SparsificationLemma_Mach_Walk
import Definitions.hex_36.hex_9f.Def_UniformInK_Cert_Walk
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_77.hex_a7.Def_SparsificationLemma_Mach_Cert
set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Mach SparsificationLemma.Mach.Cert
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly CountKSatRate CountKSatRate.Cert UniformInK PaddedDescent PaddedDescent.F ClauseBound.Alg
variable {α σ : Type} [Enc α]

theorem SparsificationLemma.Mach.Cert.polyT_codeFmlP {pad : α → U} {ψ : α → PFml} (hp : PolyT pad) (hψ : PolyT ψ) : PolyT fun x => codeFmlP (pad x) (ψ x) := by sorry
