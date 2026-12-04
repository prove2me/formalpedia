-- Prove2me | Theorems.hex_0d.hex_6b.Thm_movingPrefixConvergesV9
-- name    : movingPrefixConvergesV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:59:33.208922+00:00
-- url     : https://prove2.me/theorems/0d6b10aa-cfd8-53bb-8db5-f71c67736dcd
-- title:
--   Increasing prefix counts recover a stopped measure
-- statement:
--   Finite cutoffs that exhaust the lifetime recover every count of the stopped measure.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem movingPrefixConvergesV9
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure W) (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (r : Nat → WithTop NNReal → NNReal)
    (hMon : ∀ l, Monotone (fun n => r n l))
    (hBelow : ∀ n l, 0 < l → (r n l : WithTop NNReal) < l)
    (hExh : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l → ∃ n, a ≤ r n l)
    (hPos : ∀ᵐ w ∂P, 0 < L w)
    (hSupport : ∀ᵐ w ∂P, (N w).restrict {a | (a.1 : WithTop NNReal) < L w} = N w) :
    ∀ᵐ w ∂P, ∀ A, MeasurableSet A →
      N w A = ⨆ n, (N w).restrict {a | a.1 ≤ r n (L w)} A := by sorry
