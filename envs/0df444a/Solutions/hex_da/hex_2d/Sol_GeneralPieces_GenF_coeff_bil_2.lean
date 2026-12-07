-- Prove2me | solution 2 for GeneralPieces.GenF.coeff_bil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:33:29.060091+00:00
-- url     : https://prove2.me/submissions/1a9b6ebf-4a50-42a0-85f7-1638c19c9744

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a6.hex_ac.Def_GeneralPieces_GenF_Defs
import Definitions.hex_51.hex_23.Def_GeneralPieces_GenF_Coeff
import Definitions.hex_0f.hex_65.Def_GeneralPieces_GenF_Bra
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
variable {R : Type}
theorem solution [Semiring R] (q : X → X → R) (α : X →₀ ℕ) :
    MvPowerSeries.coeff α (bil q) = if α.degree = 2 then ∑ i ∈ α.support, ∑ i' ∈ α.support, q i i' else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
