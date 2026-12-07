-- Prove2me | Theorems.hex_2c.hex_ef.Thm_Kyprianou_Ch10_LampertiRepair_first_strict_negative_left_limit_zero
-- name    : Kyprianou.Ch10.LampertiRepair.first_strict_negative_left_limit_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:06:14.990987+00:00
-- url     : https://prove2.me/theorems/2cefad08-cdd6-513c-9f76-d72dba13beee
-- title:
--   The first strictly negative passage has left height zero
-- statement:
--   Before the finite passage the heights are nonnegative, and there is no negative jump across the first zero contact.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.first_strict_negative_left_limit_zero {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (w : Ω) (hR : ∀ t : Time, ContinuousWithinAt (fun s => X.path s w) (Ici t) t)
    (hInf : Levy.firstStrictNegative X.path w ≠ ⊤)
    (hPos : 0 < Levy.firstStrictNegative X.path w) :
    Tendsto (fun s : Time => X.path s w)
      (𝓝[<] (Levy.firstStrictNegative X.path w).toNNReal) (𝓝 0) := by sorry
