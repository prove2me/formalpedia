-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivingTailMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:53:57.834514+00:00
-- url     : https://prove2.me/submissions/a832ffff-ccbc-4d0c-b6e0-871b47d8949e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (life : WithTop NNReal) (s t : NNReal)
    (h : ((s + t : NNReal) : WithTop NNReal) < life) :
    (s : WithTop NNReal) < life := by
  have hle : s ≤ s + t := le_add_of_nonneg_right zero_le
  have hleTop : (s : WithTop NNReal) ≤ ((s + t : NNReal) : WithTop NNReal) := by
    rwa [WithTop.coe_le_coe]
  exact lt_of_le_of_lt hleTop h
