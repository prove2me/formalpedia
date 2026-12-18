-- Prove2me | solution 1 for MixedTomoReduction.theorem_1_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:08:27.442551+00:00
-- url     : https://prove2.me/submissions/4f07fbf8-88b1-464c-9b05-5ce2d98fe5c6

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur
import Theorems.hex_ed.hex_96.Thm_MixedTomoReduction_theorem_6_3
import Theorems.hex_92.hex_4c.Thm_MixedTomoReduction_theorem_6_4

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

open MixedTomoReduction
/-- Theorem 1.9 (p. 10): `Mix⁺(A_GPS)` is unbiased, with the `E[ℓ(λ)]/n²` second-moment formula.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) (hn : 1 ≤ n)
    (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (hrank : ρ.rank ≤ r) :
    mixPlusMean T Tℓ ρ (fun _ v => traceB1 (gpsEst n v)) = ρ ∧
    ∃ Lower ∈ SoS (Fin d),
      mixPlusMean T Tℓ ρ (fun _ v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        (((n : ℂ) - 1) / n) • tensor2 ρ ρ +
          ((n : ℂ)⁻¹) • ((tensor2 ρ 1 + tensor2 1 ρ) * swapOp (Fin d)) +
          ((expectedHeight T ρ : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Lower := by
  exact ⟨theorem_6_3 d n hn T Tℓ ρ hρ, theorem_6_4 d n hn T Tℓ ρ hρ⟩
