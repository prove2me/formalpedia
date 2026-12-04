-- Prove2me | Theorems.hex_04.hex_0f.Thm_traceSubtypeLawEqOfAmbientMapLawEqV1
-- name    : traceSubtypeLawEqOfAmbientMapLawEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:00:12.585165+00:00
-- url     : https://prove2.me/theorems/040f3be4-060c-552f-9098-cc131f96dd51
-- title:
--   Equal ambient laws give equal laws on a trace subtype
-- statement:
--   If two measurable random variables take values in the same subtype and have equal ambient laws, their laws on the subtype with the trace sigma algebra agree. The defining subset need not be measurable.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Set
set_option autoImplicit false

theorem traceSubtypeLawEqOfAmbientMapLawEqV1
    {Ω Ξ A : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]
    (P : Measure Ω) (Q : Measure Ξ) (valid : A → Prop)
    (X : Ω → Subtype valid) (Y : Ξ → Subtype valid)
    (hX : Measurable X) (hY : Measurable Y)
    (he : P.map (fun w => (X w : A)) = Q.map (fun v => (Y v : A))) :
    P.map X = Q.map Y := by sorry
