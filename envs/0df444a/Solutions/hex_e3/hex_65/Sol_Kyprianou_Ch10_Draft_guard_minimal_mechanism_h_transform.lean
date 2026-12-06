-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_minimal_mechanism_h_transform
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:17.393611+00:00
-- url     : https://prove2.me/submissions/bd5f2369-8b02-4291-a616-d24af2147f98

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
