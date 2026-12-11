-- Prove2me | solution 1 for GKSLClosureThermalRicci.davies_edge_curvature_and_cascade_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:04:14.842261+00:00
-- url     : https://prove2.me/submissions/06a676df-8c21-4d99-a51c-cf4ad83ab181

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (Ra Rb Rc wbc cross : Int) :
    ((Ra - wbc) * wbc + cross - wbc * (Rc - wbc) + (Ra + Rb) * wbc
      = wbc * (2 * Ra + Rb - Rc) + cross) ∧
    (2 ≤ Rc → 1 * (2 * 0 + 1 - Rc) + 0 ≤ -1) := by
  refine ⟨by grind, by intro h; omega⟩
