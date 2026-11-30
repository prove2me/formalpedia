-- Prove2me | solution 1 for NullConeLastCut.uniform_signed_cut_lower_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T21:14:14.063155+00:00
-- url     : https://prove2.me/submissions/29d15411-bcef-493c-9044-9bc1e2ed67ac
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Finset.Card
import Theorems.hex_00.hex_7e.Thm_NullConeLastCut_fixed_cut_recovery_of_cycle_columns
import Theorems.hex_29.hex_33.Thm_NullConeLastCut_one_sided_replica_comparison_of_gram_sandwich
import Theorems.hex_af.hex_31.Thm_NullConeLastCut_replica_mass_bound_of_regular_comparison
import Theorems.hex_11.hex_54.Thm_NullConeLastCut_signed_cut_bound_of_reflected_regulator

open Filter
open scoped BigOperators Topology
open scoped Matrix MatrixOrder ComplexOrder

theorem solution
    {H Cycle : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq Cycle] [Nonempty Cycle]
    (kept : ℕ → Finset Cycle) (column : ℕ → Cycle → H) (exactColumn : Cycle → H)
    (X : H →L[ℂ] H)
    (size : ℕ → ℕ) (A S : (n : ℕ) → Matrix (Fin (size n)) (Fin (size n)) ℂ)
    (α β ρ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (orthogonal : ∀ n c d, c ≠ d → inner ℂ (column n c) (column n d) = 0)
    (recovers : ∀ c, Tendsto (fun n => if c ∈ kept n then column n c else 0)
      atTop (𝓝 (exactColumn c)))
    (mass : ∀ n, (∑ c ∈ kept n, ‖column n c‖ ^ 2) = (A n).trace.re)
    (positiveA : ∀ n, 0 ≤ A n) (contractionA : ∀ n, A n ≤ 1)
    (nonzeroA : ∀ n, 0 < (A n).trace.re) (positiveS : ∀ n, 0 ≤ S n)
    (lower : ∀ n, α • S n ≤ A n) (upper : ∀ n, A n ≤ β • S n)
    (regular : ∀ n, ρ * (S n).trace.re ^ 2 ≤ ((S n) ^ 2).trace.re) :
    ∃ L : ℝ, ∀ P : Finset Cycle, P.Nonempty →
      L ≤ (inner ℂ (∑ c ∈ P, exactColumn c) (X (∑ c ∈ P, exactColumn c))).re := by
  obtain ⟨fixed, dominate⟩ :=
    NullConeLastCut.fixed_cut_recovery_of_cycle_columns
      kept column exactColumn (fun n => (A n).trace.re) orthogonal recovers mass
  have compare := NullConeLastCut.one_sided_replica_comparison_of_gram_sandwich
    size A S α β ρ hα hβ positiveA contractionA nonzeroA positiveS lower upper regular
  have bound : ∀ n, (A n).trace.re ≤ β ^ 2 / (α ^ 2 * ρ) := by
    intro n
    let one (stage : ℕ) : ℝ := (A stage).trace.re
    have allCuts := NullConeLastCut.replica_mass_bound_of_regular_comparison
      (fun P : Finset ℕ => one (P.card - 1))
      (fun P : Finset ℕ => ((A (P.card - 1)) ^ 2).trace.re)
      (fun P : Finset ℕ => (S (P.card - 1)).trace.re)
      (fun P : Finset ℕ => ((S (P.card - 1)) ^ 2).trace.re)
      hβ (pow_pos hα 2) hρ (fun P _ => compare (P.card - 1))
    have nonempty : (Finset.range (n + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    have index : (Finset.range (n + 1)).card - 1 = n := by
      rw [Finset.card_range, Nat.add_sub_cancel]
    change one n ≤ β ^ 2 / (α ^ 2 * ρ)
    calc
      one n = one ((Finset.range (n + 1)).card - 1) := congrArg one index.symm
      _ ≤ _ := allCuts (Finset.range (n + 1)) nonempty
  refine ⟨-(‖X‖ * (β ^ 2 / (α ^ 2 * ρ))), ?_⟩
  exact NullConeLastCut.signed_cut_bound_of_reflected_regulator X
    (fun P => ∑ c ∈ P, exactColumn c) (fun n P => ∑ c ∈ P ∩ kept n, column n c)
    (fun n => (A n).trace.re) (β ^ 2 / (α ^ 2 * ρ)) fixed dominate bound
