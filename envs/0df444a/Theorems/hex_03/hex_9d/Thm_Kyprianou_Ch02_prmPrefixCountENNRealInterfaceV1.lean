-- Prove2me | Theorems.hex_03.hex_9d.Thm_Kyprianou_Ch02_prmPrefixCountENNRealInterfaceV1
-- name    : Kyprianou.Ch02.prmPrefixCountENNRealInterfaceV1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:41:57.335086+00:00
-- url     : https://prove2.me/theorems/039d0e0b-a0c0-5ef1-872a-220dc39836a9
-- title:
--   ENNReal measurable-function toolkit for the prefix-count monotone class
-- statement:
--   Round 41 interface certificate. The ENNReal measurable-function toolkit needed by the prefix-count monotone class (cards e8996d1b and 13a41e36), for an arbitrary measurable space on the domain: ENNReal addition, ENNReal subtraction and countable supremum of ENNReal-valued measurable maps are measurable. ENNReal subtraction is covered by the hand-proved Mathlib instance instMeasurableSub2 (ENNReal subtraction is not continuous), and the countable supremum by Measurable.iSup (ENNReal is a conditionally complete linear order with the order topology and is second countable). This is the interface the relative-complement step needs, so that the ENNReal infinity-minus-infinity term is never evaluated: on the exceptional set the count map is measurable in the ambient measurable space (the Poisson random measure structural field measurable_eval), so the exceptional part of each Borel preimage is a null measurable set and lands in the null-completion term of the target card.
-- source:
--   Kyprianou (2006), Chapter 10, mission 18389c6b; round 41 interface certificate for the prefix-count monotone class

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch02.prmPrefixCountENNRealInterfaceV1
    {Ω : Type} (s : MeasurableSpace Ω)
    (f g : Ω → ℝ≥0∞) (hf : Measurable[s] f) (hg : Measurable[s] g)
    (h : ℕ → Ω → ℝ≥0∞) (hh : ∀ n, Measurable[s] (h n)) :
    Measurable[s] (fun ω => f ω + g ω) ∧
    Measurable[s] (fun ω => f ω - g ω) ∧
    Measurable[s] (fun ω => ⨆ n, h n ω) := by sorry
