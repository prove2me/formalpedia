-- Prove2me | solution 2 for GeneralPieces.GenF.coeff_mapD
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:58.19606+00:00
-- url     : https://prove2.me/submissions/2c39071d-42a8-440a-8a16-0511f55a45f9

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_11.Def_GeneralPieces_GenF_Exp
import Mathlib.Algebra.MvPolynomial.Derivation
import Definitions.hex_39.hex_db.Def_GeneralPieces_GenF_Taylor
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open Finset MvPowerSeries
variable {X A : Type} [CommRing A] [Algebra ℚ A]
theorem solution (d : Derivation ℚ A A) (f : MvPowerSeries X A) (α : X →₀ ℕ) : coeff α (mapD d f) = d (coeff α f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
