-- Prove2me | solution 1 for Kyprianou.Ch09.bvSubordinatorLossFromActualExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:42:59.690983+00:00
-- url     : https://prove2.me/submissions/7e32b378-7423-491b-a85c-be738aea5f16

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (Jm : Measure ℝ)
    (hBV : Kyprianou.Ch09.B1.IsBVNegativeLevy P X ψ d S Jm)
    (hm : Integrable (S 1) P) (hp : 0 < ∫ ω, S 1 ω ∂P) :
    let J := fun θ : ℝ => ∫ y in Ioi (0 : ℝ), 1 - Real.exp (-θ * y) ∂Jm
    (∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ S t ω) ∧ 0 < J 1 ∧
    (∀ θ : ℝ, 0 ≤ θ → ∀ t : ℝ≥0,
      Integrable (fun ω => Real.exp (-(θ * S t ω))) P ∧
      (∫ ω, Real.exp (-(θ * S t ω)) ∂P) = Real.exp (-(t : ℝ) * J θ)) := by
  dsimp only
  obtain ⟨_,_,hX,hrep,hS,hψ⟩ := hBV
  have hnon (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ S t ω := by
    filter_upwards [hS] with ω ⟨h0,hmono⟩
    simpa only [h0] using hmono 0 t zero_le
  have hLap (θ : ℝ) (hθ : 0 ≤ θ) (t : ℝ≥0) :
      Integrable (fun ω => Real.exp (-(θ * S t ω))) P ∧
      (∫ ω, Real.exp (-(θ * S t ω)) ∂P) =
        Real.exp (-(t : ℝ) * (∫ y in Ioi (0 : ℝ), 1 - Real.exp (-θ * y) ∂Jm)) := by
    let c := Real.exp (-θ * (d * (t : ℝ)))
    have he : (fun ω => c * Real.exp (θ * X t ω)) =ᵐ[P]
        (fun ω => Real.exp (-(θ * S t ω))) := by
      filter_upwards [hrep] with ω hω
      dsimp [c]
      rw [← Real.exp_add, hω t]
      congr 1
      ring
    refine ⟨((hX θ hθ t).1.const_mul c).congr he,?_⟩
    rw [← integral_congr_ae he, integral_const_mul, (hX θ hθ t).2, hψ θ hθ]
    dsimp [c]
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨hnon,?_,hLap⟩
  have hsm := (integral_pos_iff_support_of_nonneg_ae (hnon 1) hm).1 hp
  let a := fun ω => 1 - Real.exp (-(1 * S 1 ω))
  have ha : Integrable a P := (integrable_const _).sub (hLap 1 zero_le_one 1).1
  have han : 0 ≤ᵐ[P] a := by
    filter_upwards [hnon 1] with ω hw
    dsimp [a]
    rw [one_mul, sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hw)
  have hs : Function.support a = Function.support (S 1) := by
    ext ω
    have he : Real.exp (-(1 * S 1 ω)) = 1 ↔ S 1 ω = 0 := by
      rw [← Real.exp_zero, Real.exp_eq_exp]
      simp
    change (1 - Real.exp (-(1 * S 1 ω)) ≠ 0) ↔ S 1 ω ≠ 0
    rw [ne_eq, sub_eq_zero, eq_comm, he]
  have hai : 0 < ∫ ω, a ω ∂P :=
    (integral_pos_iff_support_of_nonneg_ae han ha).2 (hs.symm ▸ hsm)
  dsimp [a] at hai
  rw [integral_sub (integrable_const _) (hLap 1 zero_le_one 1).1,
    (hLap 1 zero_le_one 1).2] at hai
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, NNReal.coe_one,
    neg_one_mul, sub_pos] at hai ⊢
  rw [← Real.exp_zero, Real.exp_lt_exp] at hai
  simp only [Real.exp_zero] at hai
  linarith
