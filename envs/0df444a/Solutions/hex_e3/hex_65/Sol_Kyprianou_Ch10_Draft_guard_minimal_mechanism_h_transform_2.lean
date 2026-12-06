-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_minimal_mechanism_h_transform
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:34.254958+00:00
-- url     : https://prove2.me/submissions/ab43e31a-b278-48ac-a8f8-ce311f8c942c

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (kappa h : ℝ≥0),
      Kyprianou.Ch10.Wormhole.hTransformMechanism
          (Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa) h =
        Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa := by
  intro kappa h
  funext theta
  simp only [Kyprianou.Ch10.Wormhole.hTransformMechanism,
    Kyprianou.Ch10.Wormhole.minimalMechanismPsi]
  have hcast : ((theta + h : ℝ≥0) : ℝ) = (theta : ℝ) + (h : ℝ) := NNReal.coe_add theta h
  rw [hcast]
  ring
