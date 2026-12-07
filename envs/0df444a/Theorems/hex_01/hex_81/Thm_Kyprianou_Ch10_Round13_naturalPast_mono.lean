-- Prove2me | Theorems.hex_01.hex_81.Thm_Kyprianou_Ch10_Round13_naturalPast_mono
-- name    : Kyprianou.Ch10.Round13.naturalPast_mono
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T21:08:28.044475+00:00
-- url     : https://prove2.me/theorems/0181cf7e-510e-50e9-8b2c-1541b521e6cc
-- title:
--   The natural past of a path is increasing in time
-- statement:
--   The natural past of a path is increasing in time: if a set of outcomes is measurable for the history up to s, it is measurable for the history up to any t at least s. This is the monotonicity that the filtration_increases field of the candidate law structure needs, and it is a statement about measurable spaces alone: the natural past at s is the comap of the path map into the product sigma-algebra on the functions from the window [0, s] to the mass, and the restriction map between the two function spaces is measurable because the preimage of a cylinder is a cylinder. No hypothesis on the path is used.
-- source:
--   Kyprianou (2006), Chapter 10; campaign round thirteen audit of the three repair obligations

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Round13.naturalPast_mono :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      {s t : Kyprianou.Ch10.Time}, s ≤ t →
      Kyprianou.Ch10.naturalPast Y s ≤ Kyprianou.Ch10.naturalPast Y t:= by
  sorry
