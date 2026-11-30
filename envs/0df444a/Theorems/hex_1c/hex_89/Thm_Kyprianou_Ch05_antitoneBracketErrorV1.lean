-- Prove2me | Theorems.hex_1c.hex_89.Thm_Kyprianou_Ch05_antitoneBracketErrorV1
-- name    : Kyprianou.Ch05.antitoneBracketErrorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:38:11.104264+00:00
-- url     : https://prove2.me/theorems/1c89549e-d6de-4e68-8dfc-74c1538ca53e
-- title:
--   Control the interior approximation error by two endpoint errors
-- statement:
--   Control the interior approximation error by two endpoint errors
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.antitoneBracketErrorV1 (f g : Real → Real) (a x b e : Real) (ha : a ≤ x) (hb : x ≤ b)
    (hf : AntitoneOn f (Icc a b))
    (hga : |g a-g x| < e) (hgb : |g b-g x| < e)
    (hfa : |f a-g a| < e) (hfb : |f b-g b| < e) :
    |f x-g x| < 2*e := by sorry
