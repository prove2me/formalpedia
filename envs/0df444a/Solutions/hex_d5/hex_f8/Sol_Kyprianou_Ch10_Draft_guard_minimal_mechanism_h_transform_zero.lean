-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_minimal_mechanism_h_transform_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:17.380206+00:00
-- url     : https://prove2.me/submissions/f1a1d782-02f5-435a-a39e-594ee16901a6

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (psi : Kyprianou.Ch10.Mechanism) (h : ℝ≥0),
      Kyprianou.Ch10.Wormhole.hTransformMechanism psi h 0 = 0 := by
  intro psi h
  simp [Kyprianou.Ch10.Wormhole.hTransformMechanism]
