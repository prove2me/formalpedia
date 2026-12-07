-- Prove2me | solution 2 for GeneralPieces.GenF.degree_add_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:34.067723+00:00
-- url     : https://prove2.me/submissions/d1fc3d41-1288-4558-9a2a-b7eebe3c6b32

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_39.hex_db.Def_GeneralPieces_GenF_Taylor
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Definitions.hex_ad.hex_f9.Def_GeneralPieces_GenF_PDeriv
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open Finset MvPowerSeries
variable {X A : Type} [CommRing A] [Algebra ℚ A]
theorem solution (α : X →₀ ℕ) (i : X) : (α + Finsupp.single i 1).degree = α.degree + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
