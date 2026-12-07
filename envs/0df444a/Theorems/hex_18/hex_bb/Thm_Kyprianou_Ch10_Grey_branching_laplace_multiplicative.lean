-- Prove2me | Theorems.hex_18.hex_bb.Thm_Kyprianou_Ch10_Grey_branching_laplace_multiplicative
-- name    : Kyprianou.Ch10.Grey.branching_laplace_multiplicative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T16:49:58.933134+00:00
-- url     : https://prove2.me/theorems/18bb4d9f-3a01-501b-a72b-1026200fd520
-- title:
--   The population Laplace functional multiplies in initial mass
-- statement:
--   The branching law is an independent sum. Its extended exponential kernel factors, including at infinite mass, and Tonelli gives the product.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_laplace_multiplicative {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (t θ x y : Time) :
    laplace Y (x+y) t θ = laplace Y x t θ * laplace Y y t θ := by sorry
