-- Prove2me | Theorems.hex_38.hex_3d.Thm_Kyprianou_Ch06_Bridges_markRectMonoBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectMonoBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:14:09.735015+00:00
-- url     : https://prove2.me/theorems/383d9861-425b-5140-b97d-02985c7e75a4
-- title:
--   Marked rectangle monotone in both arguments
-- statement:
--   Marked rectangles are monotone in both label and mark arguments.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; monotonicity step for 0287c802 for bb6645a7: joint monotonicity supports exhaustion by finite-intensity rectangles.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectMonoBothV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2)
    (hL : L1 ⊆ L2) (hm : m1 ⊆ m2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ⊆
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} := by sorry
