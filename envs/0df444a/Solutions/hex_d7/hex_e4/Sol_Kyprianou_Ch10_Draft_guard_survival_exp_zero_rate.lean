-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_survival_exp_zero_rate
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:04:00.751667+00:00
-- url     : https://prove2.me/submissions/f5aa9a46-7e91-4538-9631-c5908a8a7dbd


import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter
theorem solution :
    ∀ (x : ℝ), Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform 0 x = 1 := by
  intro x
  simp [Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform,
        Kyprianou.Ch10.Wormhole.R5.killingLaplaceExponent]
