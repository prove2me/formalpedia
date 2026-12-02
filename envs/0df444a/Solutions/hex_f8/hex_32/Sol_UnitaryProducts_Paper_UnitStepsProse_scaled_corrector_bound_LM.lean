-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.scaled_corrector_bound_LM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:57.33127+00:00
-- url     : https://prove2.me/submissions/75d66823-737c-4a96-acfe-bf3563d2a08f

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Set MeasureTheory Complex Real Filter
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution {E : Type*} [SeminormedAddCommGroup E]
    {Y : E} {T L c₀ τ : ℝ} {N : ℕ} (hL : 0 ≤ L)
    (hy : ‖Y‖ ≤ (c₀ + τ ^ 2 / 2) * (T / (N : ℝ) ^ 2) * L) :
    N * L * ‖Y‖ ≤ N * L * (c₀ + τ ^ 2 / 2) * (T / (N : ℝ) ^ 2) * L ∧
      N * L * (c₀ + τ ^ 2 / 2) * (T / (N : ℝ) ^ 2) * L =
        (c₀ + τ ^ 2 / 2) * (T / N) * L ^ 2 := by
  constructor
  · exact (mul_le_mul_of_nonneg_left hy (mul_nonneg (Nat.cast_nonneg N) hL)).trans_eq
      (by ring)
  · convert congrArg (fun z ↦ (c₀ + τ ^ 2 / 2) * T * L ^ 2 * z)
      (div_self_mul_self' (N : ℝ)) using 1 <;> ring
end UnitaryProducts.Paper.UnitStepsProse
