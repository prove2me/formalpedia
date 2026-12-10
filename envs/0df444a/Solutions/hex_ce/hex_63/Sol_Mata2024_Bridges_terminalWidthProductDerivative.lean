-- Prove2me | solution 1 for Mata2024.Bridges.terminalWidthProductDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:02:22.260577+00:00
-- url     : https://prove2.me/submissions/53a3fb4a-9d2b-47b0-9774-5c749ce90a20

import Theorems.hex_c0.hex_c8.Thm_Mata2024_Bridges_terminalWidthDerivativeFromL1Gap
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w : ℝ→ℝ) (hw : Measurable w) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ x ≥ 0, ∀ y ≥ 0, |w x-w y| ≤ C*|x-y|)
    (s : ℝ→ℝ) (hs : ∀ x ≥ 0, Tendsto (fun ε : ℝ => (w (x+ε)-w x)/ε) (𝓝[>]0) (𝓝 (s x)))
    (B : ℝ→A→ℝ) (b : ℝ) (hmB : ∀ u,Measurable (B u)) (hB : ∀ u a,0≤B u a)
    (m : A→ℝ) (hm : Measurable m) (hM : ∀ a,m a=0 ∨ m a=1)
    (hD : ∀ ε > 0,∀ᵐ a ∂μ,(B (b+ε) a-B b a)/ε ∈ Icc (0:ℝ) 1)
    (hL1 : Tendsto (fun ε : ℝ => ∫ a, |(B (b+ε) a-B b a)/ε-m a| ∂μ) (𝓝[>]0) (𝓝 0))
    (O : ℝ→ℝ) (α z : ℝ) (hα : 0<α)
    (hi : ∀ u ≥ b, Integrable (fun a => w (B u a)) μ)
    (hEq : ∀ u ≥ b, (∫ a,w (B u a) ∂μ)=α*O u)
    (hR : (∫ a,m a*s (B b a) ∂μ)=α*z) :
    Tendsto (fun ε : ℝ => (O (b+ε)-O b)/ε) (𝓝[>]0) (𝓝 z) := by
  let d (ε : ℝ) (a : A) := (B (b+ε) a-B b a)/ε
  have H := Mata2024.Bridges.terminalWidthDerivativeFromL1Gap μ w hw C hC hL
    (B b) (hmB b) (hB b) s hs m hm hM d
    (fun ε _ => ((hmB (b+ε)).sub (hmB b)).div_const ε) hD hL1
  rw [hR] at H
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>]0, 0<ε := self_mem_nhdsWithin
  have hE : ∀ᶠ ε : ℝ in 𝓝[>]0,
      (∫ a,(w (B b a+ε*d ε a)-w (B b a))/ε ∂μ) =
        α*((O (b+ε)-O b)/ε) := by
    filter_upwards [hpos] with ε he
    have H (a : A) : B b a+ε*d ε a=B (b+ε) a := by
      unfold d
      field_simp [he.ne']
      ring
    simp_rw [H]
    rw [integral_div,integral_sub (hi _ (le_add_of_nonneg_right he.le)) (hi _ le_rfl),
      hEq _ (le_add_of_nonneg_right he.le),hEq _ le_rfl]
    ring
  have Z := (H.congr' hE).const_mul α⁻¹
  simpa only [← mul_assoc,inv_mul_cancel₀ hα.ne',one_mul] using Z
