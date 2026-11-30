-- Prove2me | Theorems.hex_35.hex_b7.Thm_VariableBound_Arith_const_le
-- name    : VariableBound.Arith.const_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:51:56.534296+00:00
-- url     : https://prove2.me/theorems/35b7ff2a-e237-4ee5-bed5-876ad9ee1ed6
-- title:
--   Arith: const le
-- statement:
--   For k ≥ 1, the constant of `StNeedD` is at most a constant times k².
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Top/ArithTop.lean#L37-L47
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Top/ArithTop.lean#L37-L47

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_50.hex_a3.Def_VariableBound_Top_ArithDefs
import Definitions.hex_30.hex_3b.Def_ClauseBound_ParityChecks_ArithAux
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_f1.hex_3a.Def_ClauseBound_TopN_ArithR
import Definitions.hex_f1.hex_3a.Def_ClauseBound_TopN_ArithR
import Definitions.hex_d9.hex_fd.Def_UniformInK_Top_ArithTop
import Definitions.hex_d9.hex_fd.Def_UniformInK_Top_ArithTop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_a0.hex_01.Def_VariableBound_Top_ArithTop
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
open VariableBound VariableBound.Arith
open Groundwork PaddedDescent PaddedDescent.F CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.Arith ClauseBound.ParityChecks UniformInK UniformInK.Arith

theorem VariableBound.Arith.const_le {k : ℕ} (hk : 1 ≤ k) (C₀ A₁ : ℕ) : 140 * k * (35 * k) + ccD k C₀ * A₁ + 1 ≤ (140 * 35 + (ccD 0 C₀ + 140) * A₁ + 1) * k ^ 2 := by sorry
