-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_survival_exp_zero_rate
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:04:02.933211+00:00
-- url     : https://prove2.me/submissions/9754bea5-58ad-4ae5-a78d-2c85f3f6994a


import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter
theorem solution :
    ∀ (x : ℝ), Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform 0 x = 1 := by
  intro x
  simp [Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform,
        Kyprianou.Ch10.Wormhole.R5.killingLaplaceExponent]
