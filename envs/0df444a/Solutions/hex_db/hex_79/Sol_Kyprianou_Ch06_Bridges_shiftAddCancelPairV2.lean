-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddCancelPairV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:13:59.815632+00:00
-- url     : https://prove2.me/submissions/93f51c6f-88d3-4c45-8790-f2b060001740

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_3e.hex_fe.Thm_Kyprianou_Ch06_Bridges_shiftSubAddV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2)
    (h : s ≤ a.1) : ((a.1 - s + s : NNReal), a.2) = a := by
  have h1 : (a.1 - s) + s = a.1 :=
    Kyprianou.Ch06.Bridges.shiftSubAddV2 s a.1 h
  obtain ⟨x, y⟩ := a
  simp only at h h1 ⊢
  rw [h1]
