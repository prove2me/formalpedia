-- Prove2me | solution 1 for Given.eStarZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:56:31.143476+00:00
-- url     : https://prove2.me/submissions/77095b03-13a2-4955-8d17-fe59b7284739

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b1.hex_37.Def_Given_Level
import Mathlib.Tactic
import Definitions.hex_43.hex_1a.Def_Given_End
import Theorems.hex_b0.hex_39.Thm_Given_levelProposition
import Theorems.hex_42.hex_15.Thm_Printed_eStarZero_of
import Theorems.hex_8e.hex_6d.Thm_Printed_levelProposition


set_option autoImplicit false
section
section
open Given
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
namespace Given
theorem _root_.solution : EStarZero := eStarZero_of levelProposition
end Given
