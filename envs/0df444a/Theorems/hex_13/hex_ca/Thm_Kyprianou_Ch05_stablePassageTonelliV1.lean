-- Prove2me | Theorems.hex_13.hex_ca.Thm_Kyprianou_Ch05_stablePassageTonelliV1
-- name    : Kyprianou.Ch05.stablePassageTonelliV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:34:41.109878+00:00
-- url     : https://prove2.me/theorems/13caa4a2-64ac-49b9-b4ec-6b5e63b93404
-- title:
--   Reorder nonnegative passage-density integrals
-- statement:
--   Reorder nonnegative passage-density integrals
-- source:
--   Kyprianou (2006), Exercise 5.6(iii)

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePassageTonelliV1 (f g : Real → ENNReal) (hf : Measurable f) (hg : Measurable g)
    (x : Real) (A B : Set Real) :
    (∫⁻ y in B, f (x-y) * (∫⁻ u in A, g (u+y) ∂volume) ∂volume) =
      ∫⁻ u in A, ∫⁻ y in B, f (x-y) * g (u+y) ∂volume := by sorry
