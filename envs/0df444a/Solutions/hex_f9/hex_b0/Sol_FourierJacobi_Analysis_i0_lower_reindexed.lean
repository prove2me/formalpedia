-- Prove2me | solution 1 for FourierJacobi.Analysis.i0_lower_reindexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:22:08.17432+00:00
-- url     : https://prove2.me/submissions/925f1e80-32ff-42c5-8a73-76d30cbd5029

import Definitions.hex_56.hex_31.Def_FourierJacobi_Analysis_ValuationSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d7.hex_cf.Def_FourierJacobi_Analysis_I0Complete
import Theorems.hex_d4.hex_a3.Thm_FourierJacobi_Analysis_i0LowerRow_cartan
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val



set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace FourierJacobi.Analysis
theorem _root_.solution (neg : Bool) (t d U V T : ℂ) (n : ℕ × ℕ × ℕ) :
    i0Shell t d U V T (i0LowerRowEquiv neg n).val =
      ((1 - t ^ 2) ^ 2 * i0KInitial neg t d V T * (T * U * t ^ 2) *
        (T * U * t ^ 4)) * (i0KRatio neg t d V T) ^ n.1 *
        (T * U * t ^ 2) ^ n.2.1 * (T * U * t ^ 4) ^ n.2.2 := by
  unfold i0Shell
  rw [i0LowerRow_cartan]
  cases neg <;> simp only [i0LowerRowEquiv, Equiv.coe_fn_mk, i0KInitial,
    i0KRatio, Bool.false_eq_true, ↓reduceIte]
  · have he : 3 * (n.1 : ℤ) + 2 * (-(2 * (n.1 : ℤ)) - n.2.1 - 1) +
        2 * (-(n.1 : ℤ) - n.2.1 - n.2.2 - 2) +
        3 * (2 * n.2.1 + 2 * n.2.2 + 4) + 4 * n.1 =
        ((n.1 + 2 * n.2.1 + 4 * n.2.2 + 6 : ℕ) : ℤ) := by omega
    have hl : (2 * (n.2.1 : ℤ) + 2 * n.2.2 + 4) / 2 =
        ((n.2.1 + n.2.2 + 2 : ℕ) : ℤ) := by omega
    rw [he, hl]
    simp only [zpow_natCast, pow_add, pow_mul, mul_pow, pow_one]
    ring
  · have he : 3 * (-(n.1 : ℤ) - 1) + 2 * (-0 - (n.2.1 : ℤ) - 1) +
        2 * (-0 - (n.2.1 : ℤ) - n.2.2 - 2) +
        3 * (2 * n.2.1 + 2 * n.2.2 + 4) + 4 * (n.1 + 1) =
        ((n.1 + 1 + 2 * n.2.1 + 4 * n.2.2 + 6 : ℕ) : ℤ) := by omega
    have hl : (2 * (n.2.1 : ℤ) + 2 * n.2.2 + 4) / 2 =
        ((n.2.1 + n.2.2 + 2 : ℕ) : ℤ) := by omega
    have hb : (n.1 : ℤ) + 1 = ((n.1 + 1 : ℕ) : ℤ) := by omega
    have hk : -(n.1 : ℤ) - 1 = -((n.1 + 1 : ℕ) : ℤ) := by omega
    rw [he, hl, hb, hk]
    simp only [zpow_neg, zpow_natCast, pow_add, pow_mul, mul_pow, pow_one,
      mul_inv_rev, div_eq_mul_inv, inv_pow]
    ring
end FourierJacobi.Analysis
