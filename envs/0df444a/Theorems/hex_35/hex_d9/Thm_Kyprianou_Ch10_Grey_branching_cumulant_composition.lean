-- Prove2me | Theorems.hex_35.hex_d9.Thm_Kyprianou_Ch10_Grey_branching_cumulant_composition
-- name    : Kyprianou.Ch10.Grey.branching_cumulant_composition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:43:08.552182+00:00
-- url     : https://prove2.me/theorems/35d9b110-6549-5059-9cd5-ef1338c89380
-- title:
--   The original branching cumulants form a composition semigroup
-- statement:
--   Condition the Laplace transform at the intermediate time. The finite and infinite state kernels give the exact composed transform, and evaluating at unit mass identifies the cumulants.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_cumulant_composition {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (u : Time → Time → Time)
    (hu : HasCumulant Y u) (s t θ : Time) :
    u (s+t) θ = u s (u t θ) := by sorry
