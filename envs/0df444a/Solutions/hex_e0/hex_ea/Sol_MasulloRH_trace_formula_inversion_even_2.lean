-- Prove2me | solution 2 for MasulloRH.trace_formula_inversion_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:12:36.744793+00:00
-- url     : https://prove2.me/submissions/1615f18f-77c8-4269-881d-06e783288b53

import Mathlib
import Definitions.hex_94.hex_55.Def_MasulloRH_RationalTrace
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_fc.hex_9e.Thm_MasulloRH_trace_formula_rational_iff_RH

open MasulloRH MeasureTheory Set
set_option autoImplicit false
namespace MasulloRH
end MasulloRH
open MasulloRH

theorem solution (α : ℝ) (hα : 0 < α) (φ : ℝ → ℂ) (hφ : IsRationalTraceTest φ)
    (heven : ∀ t : ℝ, 0 < t → φ t⁻¹ = φ t) :
    IntegrableOn (realTraceIntegrand φ) (Ioi 1) ∧
    Summable (primePowerTraceTerm φ) ∧ Summable (zetaTraceTerm φ α) ∧
    (∫ t in Ioi (1 : ℝ), realTraceIntegrand φ t) +
      (∑' i : Nat.Primes × ℕ, primePowerTraceTerm φ i) =
      mellin φ (1 / 2) + mellin φ (-1 / 2) -
        ∑' ρ : ZetaZerosInTraceStrip α, zetaTraceTerm φ α ρ :=
  MasulloRH.trace_formula_rational_iff_RH.mpr mathlib_riemannHypothesis α hα φ hφ
