-- Prove2me | solution 2 for MasulloRH.regular_width_one_sided_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:20.26947+00:00
-- url     : https://prove2.me/submissions/307026a2-76bc-48ba-8629-9efd3efc6ebb

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_8d.hex_3f.Thm_MasulloAudit_one_sided_regular_windows_iff_RH

open MasulloRH MeasureTheory Set Filter Topology

theorem solution (β : ℝ) (hβ : 0 < β)
    (hreg : ∀ ρ : ZetaZerosInTraceStrip (1/2), |ρ.val.re - 1/2| ≠ β)
    (φ : ℝ → ℂ) (hφ : IsRationalTraceTest φ) (hpos : tsupport φ ⊆ Ioi 1) :
    (∫ t in Ioi (1 : ℝ), realTraceIntegrand φ t) + (∑' i : Nat.Primes × ℕ, primePowerTraceTerm φ i) =
      mellin φ (1/2) + mellin φ (-1/2) - ∑' ρ : ZetaZerosInTraceStrip β, zetaTraceTerm φ β ρ :=
  MasulloAudit.one_sided_regular_windows_iff_RH.mpr mathlib_riemannHypothesis β hβ hreg φ hφ hpos
