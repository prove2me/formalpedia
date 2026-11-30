-- Prove2me | solution 1 for FourierJacobi.Analysis.i0MiddleRow_cartan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:21:13.426183+00:00
-- url     : https://prove2.me/submissions/8159569c-86c5-4667-880f-0051f0b1bc8c

import Definitions.hex_56.hex_31.Def_FourierJacobi_Analysis_ValuationSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d7.hex_cf.Def_FourierJacobi_Analysis_I0Complete
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_c3.hex_00.Thm_FourierJacobi_Valuations_tableZero_correct
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val



set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace FourierJacobi.Analysis
theorem _root_.solution (neg : Bool) (n : ℕ × ℕ × ℕ) :
    cartanIndices 0 (i0MiddleRowEquiv neg n).val.1
      (i0MiddleRowEquiv neg n).val.2.1 (i0MiddleRowEquiv neg n).val.2.2 0 =
      (2 * (n.2.2 : ℤ) + 2, (if neg then (n.1 : ℤ) + 1 else n.1) + 2 * n.2.1) := by
  rw [← tableZero_correct]
  cases neg <;> simp only [i0MiddleRowEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  all_goals unfold tableZero; split_ifs <;> simp only [Prod.mk.injEq, and_true, true_and] <;> omega
end FourierJacobi.Analysis
