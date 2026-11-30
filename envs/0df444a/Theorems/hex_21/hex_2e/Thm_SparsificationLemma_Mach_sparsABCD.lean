-- Prove2me | Theorems.hex_21.hex_2e.Thm_SparsificationLemma_Mach_sparsABCD
-- name    : SparsificationLemma.Mach.sparsABCD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:03:34.865867+00:00
-- url     : https://prove2.me/theorems/212e21db-2429-4eb6-86c8-7c6549281cb2
-- title:
--   Mach: spars ABCD
-- statement:
--   The theorem on sparsification, parts (a) to (d), from `Prints`, the statement that one machine
--   prints the outputs (proved as `prints` in Mach/Main.lean).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Full.lean#L168-L168
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Full.lean#L168-L168

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_fd.hex_4b.Def_SparsificationLemma_Mach_Defs
import Definitions.hex_af.hex_ca.Def_SparsificationLemma_Geo_S
import Definitions.hex_e1.hex_dc.Def_SparsificationLemma_Mach_Len
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ba.hex_8c.Def_SparsificationLemma_Mach_Full
set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Mach
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSatRate UniformInK PaddedDescent SparsificationLemma.Geo Turing

theorem SparsificationLemma.Mach.sparsABCD (hP : Prints) : SparsABCD := by sorry
