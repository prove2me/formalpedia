-- Prove2me | solution 1 for Noncomputability.Advances.wordFilter_integral
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:15:22.926948+00:00
-- url     : https://prove2.me/submissions/72fea78e-309f-40cb-99dd-d54b18725c67

import Definitions.hex_4b.hex_4d.Def_NCLimits
import Definitions.hex_1f.hex_2a.Def_NCPolynomials
import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Advances.Decay.PolynomialSharp -/
section
/-! Operator approximation with the integral exponent of Section VIII. -/

noncomputable section
namespace Noncomputability.Advances
open Polynomial Finset
open scoped Matrix

variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]

/-- The sharp integral exponent holds with a prefactor independent of n. -/
theorem wordFilter_integral (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (n : ℕ) (v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌊v * (n : ℝ)⌋₊ ∧ ∀ y : PairWords E B n → ℂ,
      ∑ i, ‖(wordFilter P p *ᵥ y) i - (wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤
        Real.exp (Real.log ((1+v)/(1-v)) -
          n * (∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) * ∑ i, ‖y i‖ ^ 2 := by
  obtain ⟨p, hp, h⟩ := discrete_projection_integral n v hn hv hv'
  refine ⟨p, hp, wordFilter_error P hP hi p _ ?_⟩
  intro i hi'
  exact le_trans (single_le_sum (f := fun j : ℕ =>
    ((if j = 0 then 1 else 0 : ℝ) - p.eval (j : ℝ))^2) (fun _ _ => sq_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hi'))) h

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances
open Polynomial
open scoped Matrix

theorem solution : ∀ {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B] (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (n : ℕ) (v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hv' : v < 1),
    ∃ p : ℝ[X], p.natDegree ≤ ⌊v * (n : ℝ)⌋₊ ∧ ∀ y : PairWords E B n → ℂ,
      ∑ i, ‖(wordFilter P p *ᵥ y) i - (wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤
        Real.exp (Real.log ((1+v)/(1-v)) -
          n * (∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) * ∑ i, ‖y i‖ ^ 2 :=
  @Noncomputability.Advances.wordFilter_integral
