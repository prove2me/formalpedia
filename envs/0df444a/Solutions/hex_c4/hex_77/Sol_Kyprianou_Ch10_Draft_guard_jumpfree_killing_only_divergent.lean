-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_jumpfree_killing_only_divergent
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:53:06.151466+00:00
-- url     : https://prove2.me/submissions/28b05597-5f9f-446b-8f32-99695e861daa

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    Kyprianou.Ch10.GreyNearZeroDivergence
      (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 0 0) := by
  intro δ hδ
  have hrec : ∀ s : ℝ,
      Kyprianou.Ch10.reciprocalAbsMechanism
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 0 0) (Real.toNNReal s) = ⊤ := by
    intro s
    have hpsi : Kyprianou.Ch10.Mechanism.psi
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 0 0) (Real.toNNReal s) = 0 := by
      have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand (Real.toNNReal s) z ∂
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 0 0).jumps) = 0 := by
        simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
      simp only [Kyprianou.Ch10.Mechanism.psi]
      rw [hj]
      simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
    rw [Kyprianou.Ch10.reciprocalAbsMechanism]
    simp [hpsi]
  calc
    (∫⁻ s in Set.Ioc (0 : ℝ) (δ : ℝ),
        Kyprianou.Ch10.reciprocalAbsMechanism
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 0 0) (Real.toNNReal s)
          ∂ (volume : Measure ℝ))
        = ∫⁻ _ in Set.Ioc (0 : ℝ) (δ : ℝ), (⊤ : ℝ≥0∞) ∂ (volume : Measure ℝ) := by
          apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc
          intro s hs
          exact hrec s
    _ = ⊤ * (volume : Measure ℝ) (Set.Ioc (0 : ℝ) (δ : ℝ)) := by
          rw [MeasureTheory.setLIntegral_const]
    _ = ⊤ := by
      have hv : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) (δ : ℝ)) ≠ 0 := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_zero_iff.mpr (by
          have hδr : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
          linarith)
      rw [ENNReal.top_mul hv]
