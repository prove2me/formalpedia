-- Prove2me | Theorems.hex_3e.hex_4e.Thm_LoeffenRenaud2010_Bridges_measurable_nat_indexed_eval
-- name    : LoeffenRenaud2010.Bridges.measurable_nat_indexed_eval
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:28.30949+00:00
-- url     : https://prove2.me/theorems/3e4e3eb0-0694-5e06-bce9-41a2ddea135e
-- title:
--   A measurable integer index selects a measurable section
-- statement:
--   The inverse image is a countable union over the selected integer.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.measurable_nat_indexed_eval {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (k : Ω → ℕ) (hk : Measurable k) (f : ℕ → Ω → G)
    (hf : ∀ n, Measurable (f n)) : Measurable (fun w => f (k w) w) := by
  sorry
