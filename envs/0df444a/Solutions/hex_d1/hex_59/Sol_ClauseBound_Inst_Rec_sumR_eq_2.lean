-- Prove2me | solution 2 for ClauseBound.Inst.Rec.sumR_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:56.266886+00:00
-- url     : https://prove2.me/submissions/54513c0e-a431-4448-873d-2b544d05421e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_71.Def_ClauseBound_Alg_Data
import Definitions.hex_5b.hex_f4.Def_ClauseBound_Rec_Defs
import Definitions.hex_d8.hex_24.Def_ClauseBound_Rec_CountRow
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_c2.hex_31.Def_ClauseBound_Inst_RecArith
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Rec
open Finset Polynomial Groundwork PaddedDescent.F ClauseBound.Rec
theorem solution (w : ℕ) (f : ℕ → ℤ) : sumR w f = ∑ k ∈ range w, f k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
