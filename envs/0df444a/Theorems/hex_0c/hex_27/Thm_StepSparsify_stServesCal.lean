-- Prove2me | Theorems.hex_0c.hex_27.Thm_StepSparsify_stServesCal
-- name    : StepSparsify.stServesCal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:54:26.214207+00:00
-- url     : https://prove2.me/theorems/0c271a08-8ce0-48ea-9234-6a60f8b05401
-- title:
--   Step Sparsify: st Serves Cal
-- statement:
--   Calabro's thresholds serve, if they are polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/StepSparsify/CalServes.lean#L78-L87
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/StepSparsify/CalServes.lean#L78-L87

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_ac.Def_StepSparsify_Defs
import Definitions.hex_a5.hex_4c.Def_StepSparsify_CalNumbers
import Definitions.hex_52.hex_1f.Def_StepSparsify_CalLeaves
import Definitions.hex_30.hex_c5.Def_StepSparsify_CertThCal
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_8a.hex_8d.Def_UniformInK_Cert_Sparsify
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_cc.hex_0c.Def_StepSparsify_CalServes
set_option autoImplicit false
section
section
open StepSparsify
open Finset Groundwork Groundwork.Sparsify WidthK.Prog CountKSat CountKSat.Poly PaddedDescent UniformInK UniformInK.CertSparsify SparsificationLemma

theorem StepSparsify.stServesCal (hT : StCertThCal) : StServesCal := by sorry
