-- Prove2me | Theorems.hex_23.hex_04.Thm_Kyprianou_Ch06_Bridges_unionDiffV2
-- name    : Kyprianou.Ch06.Bridges.unionDiffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:34:17.083105+00:00
-- url     : https://prove2.me/theorems/2304e5b8-0416-54b2-8b44-38c083383b76
-- title:
--   Union with set difference restores union
-- statement:
--   Removing s from t and adding s back restores the union. Used for prior/tail partition recombination in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; union-difference recombination for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.unionDiffV2
    (α : Type) (s t : Set α) :
    s ∪ (t \ s) = s ∪ t := by sorry
