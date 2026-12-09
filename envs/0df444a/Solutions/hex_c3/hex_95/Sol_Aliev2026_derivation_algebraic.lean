-- Prove2me | solution 1 for Aliev2026.derivation_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:21:20.215556+00:00
-- url     : https://prove2.me/submissions/3898a181-c354-48ee-b41b-f21edd8e10cf

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib
namespace Aliev2026

theorem derivation_algebraic_aux (D : Derivation ℚ ℝ ℝ) {α : ℝ} (hα : IsAlgebraic ℚ α) : D α = 0 := by
  have hint : IsIntegral ℚ α := hα.isIntegral
  set p := minpoly ℚ α with hp
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hne : Polynomial.aeval α (Polynomial.derivative p) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ α)
  have h0 : D (Polynomial.aeval α p) = 0 := by rw [minpoly.aeval]; exact D.map_zero
  rw [Derivation.map_aeval, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left hne

end Aliev2026

theorem solution (D : Derivation ℚ ℝ ℝ) {α : ℝ} (hα : IsAlgebraic ℚ α) : D α = 0 :=
  Aliev2026.derivation_algebraic_aux D hα
