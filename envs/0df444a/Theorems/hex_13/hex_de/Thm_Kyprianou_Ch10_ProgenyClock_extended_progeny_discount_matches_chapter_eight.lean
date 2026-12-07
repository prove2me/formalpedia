-- Prove2me | Theorems.hex_13.hex_de.Thm_Kyprianou_Ch10_ProgenyClock_extended_progeny_discount_matches_chapter_eight
-- name    : Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_matches_chapter_eight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T04:16:57.144281+00:00
-- url     : https://prove2.me/theorems/13de175d-c8a7-5428-ba68-a00a77d7d852
-- title:
--   The progeny discount equals the Chapter 8 discount
-- statement:
--   At finite stopping times both are the same exponential. Both vanish at infinite time even at the zero parameter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extendedProgenyLaplace)
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_matches_chapter_eight
    (q : Time) (τ : WithTop Time) :
    extendedProgenyLaplace q (show Mass from τ) =
      ENNReal.ofReal (discountedAt (q : ℝ) τ) := by sorry
