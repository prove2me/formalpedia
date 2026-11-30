-- Prove2me | Theorems.hex_15.hex_e5.Thm_CliqueLevels_Proof_factor_mono
-- name    : CliqueLevels.Proof.factor_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:37:11.600248+00:00
-- url     : https://prove2.me/theorems/15e5f09b-ca6f-4b6f-b604-77aa6aed434f
-- title:
--   Proof: factor mono
-- statement:
--   The polynomial factor grows with the constant.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/GenLevels.lean#L137-L142
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/GenLevels.lean#L137-L142

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1b.hex_bb.Def_CountedToPadded_GenLevelsDefs
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_87.hex_77.Def_ToTuring_Closure_Fold
import Definitions.hex_14.hex_15.Def_ToTuring_Closure_Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_0b.hex_47.Def_CountedToPadded_GenLevels
set_option autoImplicit false
section
section
open CliqueLevels CliqueLevels.Proof
open Groundwork Printed

theorem CliqueLevels.Proof.factor_mono {K C₀ C₁ lam B : ℕ} (hK : 1 ≤ K) (hl : 1 ≤ lam) (h : C₀ ≤ C₁) : factor K C₀ lam B ≤ factor K C₁ lam B := by sorry
