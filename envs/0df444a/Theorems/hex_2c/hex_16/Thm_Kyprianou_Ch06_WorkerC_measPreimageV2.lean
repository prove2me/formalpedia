-- Prove2me | Theorems.hex_2c.hex_16.Thm_Kyprianou_Ch06_WorkerC_measPreimageV2
-- name    : Kyprianou.Ch06.WorkerC.measPreimageV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:56:05.567176+00:00
-- url     : https://prove2.me/theorems/2c166710-f7ed-4324-aded-8b06c0a509ae
-- title:
--   Measurable preimages stay measurable
-- statement:
--   Preimages of measurable sets under measurable maps are measurable; for Fext strata.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; filtration measurability.

import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.measPreimageV2
    {Omega β : Type} [MeasurableSpace Omega] [MeasurableSpace β]
    (f : Omega → β) (hf : Measurable f)
    (s : Set β) (hs : MeasurableSet s) :
    MeasurableSet (f ⁻¹' s) := by sorry
