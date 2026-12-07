-- Prove2me | solution 2 for ExplicitCost.rowPair_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:01.562532+00:00
-- url     : https://prove2.me/submissions/c7a1c030-277e-4521-8715-0de805812d68

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_01.Def_CountedRecursion_RowWeightRun
import Mathlib.Tactic
import Definitions.hex_30.hex_37.Def_CountedRecursion_RowPairRun
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
variable {ρ : ℝ} {D : PiecesCounted.Data} {c x₀ g lam y B tq Lam : ℕ} {tr : Bool} {W : ℕ → List Bool → ℤ}
theorem solution : rowPair = QueryMachine.mapIn (fun x : Parent × PsiQ => (x.1, ordered x.2)) pairLoop := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
