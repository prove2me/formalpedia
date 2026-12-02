-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_uniform_hermitian_step_approximation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:42:07.381418+00:00
-- url     : https://prove2.me/submissions/9856df82-54f4-4efc-ac9f-c8611c9b1489

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Theorems.hex_9b.hex_52.Thm_UnitaryProducts_Prose_exists_uniform_step_approximation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : ℝ → 𝕄} {a b ε : ℝ}
    (hab : a ≤ b) (hH : Regulated H a b)
    (hHh : ∀ t ∈ Icc a b, (H t).IsHermitian) (hε : 0 < ε) :
    ∃ (m : ℕ) (τ c : ℕ → ℝ) (K : ℝ → 𝕄),
      (∀ j, 0 < τ j) ∧ a + switchTime τ m = b ∧
      (∀ j < m, c j ∈ Icc a b) ∧
      (∀ j < m, ∀ t ∈ Ioo (a + switchTime τ j) (a + switchTime τ (j + 1)),
        K t = H (c j)) ∧
      (∀ t ∈ Icc a b, (K t).IsHermitian) ∧
      (∀ t ∈ Icc a b, ‖H t - K t‖ < ε) := by
  obtain ⟨m, τ, c, K, hτ, hend, hc, hp, hn, he⟩ :=
    exists_uniform_step_approximation hab hH hε
  refine ⟨m, τ, c, K, hτ, hend, hc, hp, ?_, he⟩
  intro t ht
  obtain ⟨j, hj, hjt⟩ | ⟨j, hj, hjt⟩ := checkpoint_or_mem_piece (τ := τ) m
    (t := t - a) (by constructor <;> linarith [ht.1, ht.2])
  · have htj : t = a + switchTime τ j := by linarith
    rw [htj, hn j hj]
    exact hHh _ (htj ▸ ht)
  · rw [hp j hj t ⟨by linarith [hjt.1], by linarith [hjt.2]⟩]
    exact hHh _ (hc j hj)
end UnitaryProducts.Prose
