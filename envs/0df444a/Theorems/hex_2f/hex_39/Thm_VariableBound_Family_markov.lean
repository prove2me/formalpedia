-- Prove2me | Theorems.hex_2f.hex_39.Thm_VariableBound_Family_markov
-- name    : VariableBound.Family.markov
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:09:03.465603+00:00
-- url     : https://prove2.me/theorems/2f39b15c-0a70-42fb-ba1b-9af320ab6683
-- title:
--   Family: markov
-- statement:
--   Proof of Lemma 13 (Family of checks): |Γ_u| > 16m/v with probability at most 1/16, v = 2^a, if 1
--   ≤ a, a − 1 ≤ s and 1 ≤ m: 16 times the number of these u is at most |𝔽|⁴.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Family/Main.lean#L116-L135
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Family/Main.lean#L116-L135

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_18.hex_90.Def_VariableBound_Family_Pairwise
import Definitions.hex_a6.hex_ba.Def_VariableBound_Family_SmallBias
import Definitions.hex_25.hex_b1.Def_VariableBound_Family_Main
set_option autoImplicit false
section
section
open VariableBound
open Finset AppVariables VariableBound.Pairwise
open VariableBound.Family
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m s : ℕ}

theorem VariableBound.Family.markov (bits : F ≃ₗ[ZMod 2] (Fin s → ZMod 2)) (ϑ : Fin m ↪ F) (a : ℕ) (ha1 : 1 ≤ a) (ha : a - 1 ≤ s) (hm : 1 ≤ m) :
    16 * #{u : F × F × F × F | ¬ 2 ^ a * #(Gam bits ϑ a u) ≤ 16 * m} ≤ Fintype.card F ^ 4 := by sorry
