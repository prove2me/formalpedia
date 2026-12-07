-- Prove2me | Theorems.hex_28.hex_c3.Thm_Kyprianou_Ch10_Grey_reconstructed_population_horizon_laws
-- name    : Kyprianou.Ch10.Grey.reconstructed_population_horizon_laws
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:48:39.508595+00:00
-- url     : https://prove2.me/theorems/28c3be35-38b4-5e6f-890c-b4ed880279ea
-- title:
--   Dyadic reconstruction preserves all true finite-time history laws
-- statement:
--   Every right-continuous original path is recovered along the bounded dyadic ceilings. The matching canonical prefix law and absolute continuity then transport all finite-horizon restrictions.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.reconstructed_population_horizon_laws {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (hCd : HasCadlagPaths Y) (ν : Measure (Time → Mass)) (Q : Time → Measure Ω)
    (hAbs : ∀ t, Q t ≪ Y.law x)
    (hcons : ∀ s t : Time, s ≤ t → ∀ A : Set Ω, MeasurableSet[naturalPast Y s] A → Q t A = Q s A)
    (hLaw : ∀ t : Time, ν.map (fun p => fun s : Iic t => p s) =
        (Q t).map (fun w => fun s : Iic t => Y.process s.1 w)) :
    let d := fun (t : Time) (n : ℕ) => (Nat.ceil ((t : ℝ)*(2 : ℝ)^n) : Time) / (2 : Time)^n
    let R := fun (p : Time → Mass) (t : Time) =>
      limsup (fun n : ℕ => p (min (d t n) (t+1))) atTop
    (∀ t : Time, Measurable (fun p => R p t)) ∧
      ∀ t : Time, ν.map (fun p => fun s : Iic t => R p s) =
        (Q t).map (fun w => fun s : Iic t => Y.process s.1 w) := by sorry
