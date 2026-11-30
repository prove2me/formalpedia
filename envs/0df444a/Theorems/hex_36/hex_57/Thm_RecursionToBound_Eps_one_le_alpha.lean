-- Prove2me | Theorems.hex_36.hex_57.Thm_RecursionToBound_Eps_one_le_alpha
-- name    : RecursionToBound.Eps.one_le_alpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:43:42.101552+00:00
-- url     : https://prove2.me/theorems/36577d72-a4d0-4600-8844-b852eacb070a
-- title:
--   Eps: one le alpha
-- statement:
--   α ≥ 1 for k ≥ 3 and 0 < r.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Tree.lean#L77-L78
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/RecursionToBound/Tree.lean#L77-L78

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_52.hex_1f.Def_StepSparsify_CalLeaves
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_67.hex_6c.Def_VariableBound_Printed_VariablesA_Main
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_7c.Def_RecursionToBound_Tree
import Theorems.hex_d3.hex_b7.Thm_SparsificationLemma_StepSparsify_one_le_alpha

set_option autoImplicit false
section
section
open RecursionToBound
open Finset Turing Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks UniformInK VariableBound VariableBound.Net SparsificationLemma MainTheoremForms PairsToBound
open PaddedDescent.F.Mark (occ)
open Sat3 (CNF)
open RecursionToBound.Eps

theorem RecursionToBound.Eps.one_le_alpha {k : ℕ} {r : ℕ × ℕ} (hk : 3 ≤ k) (h1 : 0 < r.1) (h2 : 0 < r.2) : 1 ≤ Cal.alphaC k (epsOf r) := by sorry
