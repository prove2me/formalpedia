-- Prove2me | Theorems.hex_46.hex_0c.Thm_SparsificationLemma_StepSparsify_sparsABC
-- name    : SparsificationLemma.StepSparsify.sparsABC
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:01:54.231362+00:00
-- url     : https://prove2.me/theorems/460c91e8-a8c3-4cf4-9acb-a7487a60b9ac
-- title:
--   Step Sparsify: spars ABC
-- statement:
--   The theorem on sparsification with Calabro's thresholds (`Cal.SparsABC`): the outputs are k-CNFs
--   on the same variables without a repeated clause, there are at most 2^(εn) of them, every satisfying
--   assignment of φ satisfies exactly one and
--   no other assignment satisfies any, and in each of them every variable occurs in at most
--   2·(8k/ε)^(3k) + 2 clauses.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/StepSparsify.lean#L60-L60
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/StepSparsify.lean#L60-L60

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7a.hex_6a.Def_SparsificationLemma_StepSparsifyDefs
import Definitions.hex_95.hex_51.Def_SparsificationLemma_Nodes
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_64.hex_d6.Def_SparsificationLemma_Len
import Definitions.hex_ae.hex_d2.Def_SparsificationLemma_Cal_Main
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
import Definitions.hex_95.hex_50.Def_SparsificationLemma_Cal_Real
import Definitions.hex_a0.hex_d7.Def_SparsificationLemma_Cal_Beta
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
import Theorems.hex_fd.hex_ad.Thm_SparsificationLemma_Cal_sparsABC

set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.StepSparsify
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate SparsificationLemma.Cal

theorem SparsificationLemma.StepSparsify.sparsABC : SparsABC := by sorry
