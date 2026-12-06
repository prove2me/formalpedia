-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_minimal_mechanism_h_transform_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:34.301689+00:00
-- url     : https://prove2.me/submissions/c5857829-2635-4b09-a4ec-0958a429d5af

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (psi : Kyprianou.Ch10.Mechanism) (h : ℝ≥0),
      Kyprianou.Ch10.Wormhole.hTransformMechanism psi h 0 = 0 := by
  intro psi h
  simp [Kyprianou.Ch10.Wormhole.hTransformMechanism]
