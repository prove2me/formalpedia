-- Prove2me | solution 1 for CortildKetels2026.two_point_imp_PL
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:50:44.898521+00:00
-- url     : https://prove2.me/submissions/c5f28cb2-641f-4436-bd8c-0e843aaa89c7

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem two_point_imp_PL_arch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ : ℝ) (hb : BddBelow (Set.range f))
    (hμ : 0 < μ) (hμL : μ < L) (h2 : TwoPointPL L μ f) :
    PLIneq μ f := by
  have hL : 0 < L := hμ.trans hμL
  refine ⟨hb, fun x => ?_⟩
  have h := h2 x x
  have hnorm : ‖x - x + (1 / L) • ∇ f x‖ = ‖∇ f x‖ / L := by
    rw [sub_self, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  rw [hnorm] at h
  have hrhs : -‖∇ f x‖ ^ 2 / (2 * L) + L / 2 * (‖∇ f x‖ / L) ^ 2 = 0 := by field_simp; ring
  rw [hrhs, sub_self, zero_add] at h
  have hden : 0 < 2 * (L - μ) := by linarith
  have hmax : max (Real.sqrt (2 * μ * (f x - ⨅ z, f z)) - L * (‖∇ f x‖ / L)) 0 = 0 := by
    have hq : (max (Real.sqrt (2 * μ * (f x - ⨅ z, f z)) - L * (‖∇ f x‖ / L)) 0) ^ 2 ≤ 0 := by
      have := (div_le_iff₀ hden).1 h; linarith
    have := le_max_right (Real.sqrt (2 * μ * (f x - ⨅ z, f z)) - L * (‖∇ f x‖ / L)) 0
    nlinarith
  have hle : Real.sqrt (2 * μ * (f x - ⨅ z, f z)) ≤ ‖∇ f x‖ := by
    have := le_max_left (Real.sqrt (2 * μ * (f x - ⨅ z, f z)) - L * (‖∇ f x‖ / L)) 0
    rw [hmax, mul_div_cancel₀ _ hL.ne'] at this; linarith
  have hnn : 0 ≤ f x - ⨅ z, f z := sub_nonneg.2 (ciInf_le hb x)
  have hsq : 2 * μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * μ * (f x - ⨅ z, f z))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [le_div_iff₀ (by positivity)]; linarith

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ : ℝ) (hb : BddBelow (Set.range f))
    (hμ : 0 < μ) (hμL : μ < L) (h2 : TwoPointPL L μ f) :
    PLIneq μ f := by
  apply CortildKetels2026.two_point_imp_PL_arch <;> assumption
