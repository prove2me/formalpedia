-- Prove2me | solution 1 for Printed.size_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:48:00.690496+00:00
-- url     : https://prove2.me/submissions/eaae4a43-9d8f-4440-b709-ad2d9a05eb29

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_98.hex_3c.Def_Printed_CodingDefs
import Definitions.hex_11.hex_eb.Def_QueryMachines_Comb
import Definitions.hex_cd.hex_ab.Def_Eight_SecNetworks_Clique
import Definitions.hex_e1.hex_d2.Def_Value_Clique
import Mathlib.Tactic
import Definitions.hex_82.hex_2f.Def_Printed_Coding
import Theorems.hex_cd.hex_71.Thm_Groundwork_RebalanceArith_size_le
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
attribute [local simp] Groundwork.size_int



set_option autoImplicit false
section
section
open Printed
open Finset Groundwork Groundwork.Prog Eight.SecNetworks QueryMachines
variable {K lam : ℕ}
namespace Printed
theorem _root_.solution {v : ℤ} {B : ℕ} (h : |v| < 2 ^ B) : size v ≤ B + 1 := by
  rw [size_int]
  have h1 : v.natAbs < 2 ^ B := by
    have : ((v.natAbs : ℕ) : ℤ) < ((2 ^ B : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact_mod_cast h
    exact_mod_cast this
  have := Nat.size_le.2 h1
  omega
end Printed
