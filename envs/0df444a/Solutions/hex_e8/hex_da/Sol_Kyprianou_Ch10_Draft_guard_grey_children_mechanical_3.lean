-- Prove2me | solution 3 for Kyprianou.Ch10.Draft.guard_grey_children_mechanical
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:31.062599+00:00
-- url     : https://prove2.me/submissions/e2ff40bd-ed8d-4bed-bdb0-2931a81e1fe4

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Wormhole.greyChildKilling T ∧
        Kyprianou.Ch10.Wormhole.greyChildReciprocal T := by
  intro T
  have hz : (fun z : ℝ≥0 => Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z) = (0 : ℝ≥0 → ℝ) := by
    funext z
    simp only [Kyprianou.Ch10.Mechanism.jumpIntegrand]
    split <;> simp
  have hI : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z ∂ T.jumps) = 0 := by
    rw [hz]
    simp
  have hzero : Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Kyprianou.Ch10.Mechanism.psi, hI]
  constructor
  · simp only [Kyprianou.Ch10.Wormhole.greyChildKilling]
    intro hk
    rw [hzero]
    simp [hk]
  · simp only [Kyprianou.Ch10.Wormhole.greyChildReciprocal]
    intro h
    simp [Kyprianou.Ch10.reciprocalAbsMechanism, h]
