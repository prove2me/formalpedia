-- Prove2me | solution 1 for Printed.stHalf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:26:43.394556+00:00
-- url     : https://prove2.me/submissions/7ae45034-faa4-4c0e-bb82-fb01cd93fc26

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d0.hex_06.Def_Printed_Close
import Definitions.hex_82.hex_2f.Def_Printed_Coding
import Definitions.hex_48.hex_c4.Def_Printed_Absorb
import Definitions.hex_1a.hex_bb.Def_QueryMachines_Poly
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Mathlib.Tactic
import Definitions.hex_a4.hex_67.Def_Printed_Achievable
import Theorems.hex_7a.hex_c8.Thm_Printed_achievable_half
import Theorems.hex_a2.hex_2a.Thm_Printed_half_mem
import Theorems.hex_8f.hex_25.Thm_Printed_eStar_le
import Theorems.hex_2a.hex_d0.Thm_Printed_eStar_nonneg
import Theorems.hex_49.hex_32.Thm_Paper_achievable_half
import Theorems.hex_1d.hex_01.Thm_Paper_eStar_le
import Theorems.hex_a3.hex_62.Thm_Paper_eStar_nonneg


set_option autoImplicit false
section
section
open Printed
open Finset Groundwork Groundwork.Prog Eight.SecNetworks QueryMachines
namespace Printed
theorem _root_.solution : StHalf := ⟨fun _ hK => achievable_half hK, eStar_le half_mem, eStar_nonneg⟩
end Printed
