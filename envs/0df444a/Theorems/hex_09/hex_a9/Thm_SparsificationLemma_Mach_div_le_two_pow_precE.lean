-- Prove2me | Theorems.hex_09.hex_a9.Thm_SparsificationLemma_Mach_div_le_two_pow_precE
-- name    : SparsificationLemma.Mach.div_le_two_pow_precE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:26:56.479256+00:00
-- url     : https://prove2.me/theorems/09a92f5a-fbc3-452b-b661-0f8b3825e344
-- title:
--   Mach: div le two pow prec E
-- statement:
--   C/ε ≤ 2^s for s = `precE C k ε`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Full.lean#L56-L62
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Full.lean#L56-L62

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

theorem SparsificationLemma.Mach.div_le_two_pow_precE (C k : ℕ) (ε : ℚ) : (C : ℝ) / (ε : ℝ) ≤ (2 : ℝ) ^ precE C k ε := by sorry
