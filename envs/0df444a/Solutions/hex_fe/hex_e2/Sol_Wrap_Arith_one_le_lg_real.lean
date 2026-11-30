-- Prove2me | solution 1 for Wrap.Arith.one_le_lg_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:19:24.439249+00:00
-- url     : https://prove2.me/submissions/2f1a1cb7-502c-48fd-9bb2-d6989f61ddba

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_9d.Def_MainTheoremFormsStatement
import Definitions.hex_a2.hex_3c.Def_Wrap_Arith
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_a7.hex_9f.Def_Wrap_ArithRate
import Theorems.hex_db.hex_01.Thm_VariableBound_Paper_lg_mono
import Theorems.hex_fa.hex_87.Thm_VariableBound_Paper_lg_two


set_option autoImplicit false
section
section
open Wrap
open MainTheoremForms
open Wrap.Arith
namespace Wrap.Arith
theorem _root_.solution {x : ℝ} (hx : 2 ≤ x) : 1 ≤ lg x := by
  rw [← VariableBound.Paper.lg_two]
  exact VariableBound.Paper.lg_mono two_pos hx
end Wrap.Arith
