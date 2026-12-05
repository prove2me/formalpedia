-- Prove2me | Theorems.hex_01.hex_cf.Thm_Kyprianou_Ch08_StageB_capped_diagonal_contact_stopping_time
-- name    : Kyprianou.Ch08.StageB.capped_diagonal_contact_stopping_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:35:21.663955+00:00
-- url     : https://prove2.me/theorems/01cfaa44-88c3-5c31-ae0f-ddd7671f0918
-- title:
--   Capped first diagonal record contact after a deterministic delay
-- statement:
--   For a continuous adapted path and its continuous adapted running maximum, the first delayed diagonal record contact capped at a deterministic horizon is a stopping time. If a contact exists strictly before the cap and after the delay, the localized stopping time itself is a contact in the prescribed window.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_56.hex_a9.Thm_AvramDividend_Classical_avram_gbB31_generic_capped_closed_hit_isStoppingTime
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option maxHeartbeats 80000
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08

/-- Localize the record-contact event by a positive deterministic delay
and a finite cap. If a contact occurs in the window before the cap,
the capped closed-set stopping time is itself a positive record contact. -/

theorem Kyprianou.Ch08.StageB.capped_diagonal_contact_stopping_time {Ω : Type} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : Adapted F B) (hM : Adapted F (runningSup B))
    (hBC : ∀ w, Continuous (fun t => B t w))
    (hMC : ∀ w, Continuous (fun t => runningSup B t w))
    (S : Set ℝ≥0) (hS : S.Countable) (hDense : Dense S) (h0 : (0 : ℝ≥0) ∈ S)
    (δ N : ℝ≥0) :
    let U (t : ℝ≥0) (w : Ω) : ℝ :=
      -|B t w - (t : ℝ)| - |runningSup B t w - B t w| - max ((δ : ℝ) - (t : ℝ)) 0
    let τ (w : Ω) := sInf ((Icc 0 N ∩ (fun t => U t w) ⁻¹' Ici 0) ∪ {N})
    MeasureTheory.IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)) ∧
    ∀ (w : Ω) (t : ℝ≥0), δ ≤ t → t < N →
      B t w = runningSup B t w → B t w = (t : ℝ) →
      δ ≤ τ w ∧ τ w ≤ t ∧
      B (τ w) w = runningSup B (τ w) w ∧ B (τ w) w = (τ w : ℝ) := by sorry
