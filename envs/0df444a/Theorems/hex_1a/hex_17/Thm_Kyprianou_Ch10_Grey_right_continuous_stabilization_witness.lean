-- Prove2me | Theorems.hex_1a.hex_17.Thm_Kyprianou_Ch10_Grey_right_continuous_stabilization_witness
-- name    : Kyprianou.Ch10.Grey.right_continuous_stabilization_witness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:20:04.030175+00:00
-- url     : https://prove2.me/theorems/1a17c34e-22fe-50a6-895d-d0be6d8c7b92
-- title:
--   Integer stabilization extends to right-continuous paths with measurable witnesses
-- statement:
--   Bracket each dyadic observation by stable integer endpoints, then pass to right limits and take the first stable integer as a measurable threshold.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.right_continuous_stabilization_witness {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Time → Ω → Mass) (hZ : ∀ t, Measurable (Z t))
    (hMono : ∀ s t : Time, s ≤ t → ∀ᵐ w ∂P, Z s w ≤ Z t w)
    (hRC : ∀ᵐ w ∂P, ∀ t : Time, Tendsto (fun s : Time => Z s w)
      (nhdsWithin t (Ici t)) (nhds (Z t w)))
    (hPF : ∀ n : ℕ, ∀ᵐ w ∂P, 0 < Z n w ∧ Z n w < ⊤)
    (hInt : ∀ᵐ w ∂P, ∃ n : ℕ, ∀ k ≥ n, Z k w = Z n w) :
    ∃ (amp stop : Ω → Mass), Measurable amp ∧ Measurable stop ∧
      P {w | 0 < amp w ∧ amp w < ⊤ ∧ stop w < ⊤ ∧
        ∀ t : Time, stop w ≤ (t : Mass) → Z t w = amp w} = 1 := by sorry
