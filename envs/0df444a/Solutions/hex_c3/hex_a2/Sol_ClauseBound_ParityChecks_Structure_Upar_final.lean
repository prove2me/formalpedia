-- Prove2me | solution 1 for ClauseBound.ParityChecks.Structure.Upar_final
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T19:19:11.237806+00:00
-- url     : https://prove2.me/submissions/7949e18d-a7d8-44cc-82f3-bb86f128a346

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c3.hex_dd.Def_ParityChecksStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_84.hex_7c.Def_ClauseBound_ParityChecks_Structure
import Theorems.hex_de.hex_3f.Thm_ClauseBound_ParityChecks_Structure_half_eq

set_option autoImplicit false
section
section
open Finset ParityChecks
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.Structure
variable {X E : Type} [Fintype X] [Fintype E] [DecidableEq E]
omit [Fintype E]
namespace ClauseBound.ParityChecks.Structure
theorem _root_.solution (V : X → Finset E) (nb r : ℕ) (Λ : ℕ → Finset E) :
    Upar V nb (r + 1) r Λ ∅ = ((∑ ξ, (omega V nb ξ : ℤ) * ∏ j' ∈ range (r + 1), ev #(Λ j' ∩ V ξ) : ℤ) : ℚ) := by
  unfold Upar
  rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  push_cast
  refine sum_congr rfl fun ξ _ => ?_
  rw [empty_inter, card_empty, pow_zero, mul_one, half_eq, prod_range_succ, mul_assoc]
end ClauseBound.ParityChecks.Structure
