-- Prove2me | solution 2 for GeneralPieces.Ring.wtQ_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:23.755535+00:00
-- url     : https://prove2.me/submissions/2370d353-674d-477b-8412-5808c00b94df

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ac.hex_90.Def_GeneralPieces_Ring_Basic
import Definitions.hex_ee.hex_0b.Def_GeneralPieces_Ring_OpFacts
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
theorem solution (n : ℕ+) (μ : List ℕ+) (k : ℤ) (ks : List ℤ) : wtQ (n :: μ) (k :: ks) = binom (-k - 1) ((n : ℤ) - 1) * wtQ μ ks := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
