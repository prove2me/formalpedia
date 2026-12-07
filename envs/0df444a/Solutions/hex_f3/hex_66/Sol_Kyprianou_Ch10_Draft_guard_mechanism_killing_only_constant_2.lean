-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_mechanism_killing_only_constant
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:04:02.940032+00:00
-- url     : https://prove2.me/submissions/d115004d-88fe-44e1-ab4a-0c0298a66e82


import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (q : ℝ≥0) (theta : ℝ≥0),
      Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) theta = -(q : ℝ) := by
  intro q theta
  have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand theta z ∂
      (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q).jumps) = 0 := by
    simp [Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism,
          Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
  simp only [Kyprianou.Ch10.Mechanism.psi]
  rw [hj]
  simp [Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism,
        Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
