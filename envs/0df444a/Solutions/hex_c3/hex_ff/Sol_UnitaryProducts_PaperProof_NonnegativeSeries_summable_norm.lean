-- Prove2me | solution 1 for UnitaryProducts.PaperProof.NonnegativeSeries.summable_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:19:57.793751+00:00
-- url     : https://prove2.me/submissions/eab20cc8-f3f4-4ba5-a566-63d117ece4f9

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [CompleteSpace A]
namespace UnitaryProducts.PaperProof
namespace NonnegativeSeries
theorem _root_.solution {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {a : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hr : r < 2 * π) :
    Summable (fun n ↦ ‖(c n : ℂ) • a ^ n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (hc.converges r ((norm_nonneg a).trans ha) hr)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le a n).trans
    (pow_le_pow_left₀ (norm_nonneg a) ha n)) (hc.nonneg n)
end NonnegativeSeries
end UnitaryProducts.PaperProof
