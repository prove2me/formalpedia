-- Prove2me | Theorems.hex_3c.hex_ee.Thm_Auto_integral_prod_mul_conj_prod_eq_zero
-- name    : Auto.integral_prod_mul_conj_prod_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:13:12.017145+00:00
-- url     : https://prove2.me/theorems/3cee66ec-e100-4b61-ba95-edf7b32c0f08
-- title:
--   Auto: integral prod mul conj prod eq zero
-- statement:
--   **Lemma 3.1, analytic half**: two products of Schwartz functions with Fourier supports
--   in Minkowski sums that are disjoint pair against zero.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L514-L528
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L514-L528

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory ContinuousLinearMap
open scoped Pointwise Convolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem Auto.integral_prod_mul_conj_prod_eq_zero (a b c d : 𝓢(V, ℂ))
    {S₁ S₂ T₁ T₂ : Set V}
    (ha : Function.support (fun ξ : V ↦ (𝓕 a) ξ) ⊆ S₁)
    (hb : Function.support (fun ξ : V ↦ (𝓕 b) ξ) ⊆ S₂)
    (hc : Function.support (fun ξ : V ↦ (𝓕 c) ξ) ⊆ T₁)
    (hd : Function.support (fun ξ : V ↦ (𝓕 d) ξ) ⊆ T₂)
    (hdisj : Disjoint (S₁ + S₂) (T₁ + T₂)) :
    ∫ x, (a x * b x) * (starRingEnd ℂ) (c x * d x) = 0 := by sorry
