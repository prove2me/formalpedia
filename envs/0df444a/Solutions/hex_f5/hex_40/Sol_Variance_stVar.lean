-- Prove2me | solution 1 for Variance.stVar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:54:06.611855+00:00
-- url     : https://prove2.me/submissions/51c8775c-1006-49fc-ba30-a6c0a5d944ed

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_da.hex_2d.Def_Variance_Cov
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_cd.hex_cf.Def_Variance_Var
import Theorems.hex_fd.hex_b5.Thm_Variance_stVarIsSumOfCov
import Theorems.hex_2e.hex_48.Thm_Variance_stHence
import Theorems.hex_a1.hex_04.Thm_Variance_stVarOf
import Theorems.hex_9f.hex_e0.Thm_Variance_stCovDisjoint
import Theorems.hex_75.hex_a4.Thm_Variance_stCovLeOne


set_option autoImplicit false
section
section
open Variance
open Finset Eight.SecNetworks
namespace Variance
theorem _root_.solution : StVar := stVarOf stVarIsSumOfCov stCovDisjoint stCovLeOne stHence
end Variance
