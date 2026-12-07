-- Prove2me | solution 2 for GeneralPieces.Ring.sum_toN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:25.015684+00:00
-- url     : https://prove2.me/submissions/068ed481-ac68-41c5-b885-87d07ffdb20f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_02.hex_ab.Def_GeneralPieces_Ring_Defs
import Definitions.hex_1e.hex_37.Def_ClauseBound_Boson_Text
import Mathlib.RingTheory.Derivation.Lie
import Definitions.hex_49.hex_52.Def_GeneralPieces_Ring_Bridge
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
theorem solution (π : Ptn) : (toN π).sum = wt π := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
