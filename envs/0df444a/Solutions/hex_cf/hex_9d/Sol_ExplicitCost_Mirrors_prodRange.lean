-- Prove2me | solution 1 for ExplicitCost.Mirrors.prodRange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:35:10.714204+00:00
-- url     : https://prove2.me/submissions/8172b612-a6a0-4a2d-a1da-700358961215

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c4.hex_b0.Def_QueryMachines_CombDefs
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Mathlib.Tactic
import Definitions.hex_76.hex_95.Def_ExplicitCost_Mirror
import Theorems.hex_27.hex_9a.Thm_ExplicitCost_Mirrors_foldRange
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.map



set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork QueryMachines
variable {Q A α α' α₁ α₁' α₂ α₂' β β' γ τ τ' : Type}
namespace ExplicitCost
namespace Mirrors
theorem _root_.solution [HasSize α] [HasSize α'] {M : QueryMachine Q A (α × ℕ) ℤ} {M' : QueryMachine Q A (α' × ℕ) ℤ} {w : α → α'} {d₁ dw d : ℕ} (hM : Mirrors M M' (Prod.map w id) d₁)
    {N : α → ℕ} {N' : α' → ℕ} (hN : ∀ a, N' (w a) = N a) (hw : ∀ a, size (w a) ≤ size a + dw) (h1 : dw + d₁ ≤ d) :
    Mirrors (QueryMachine.prodRange N M) (QueryMachine.prodRange N' M') w d :=
  Mirrors.foldRange hM Stepped.mulG hN (fun _ => rfl) hw h1
end Mirrors
end ExplicitCost
