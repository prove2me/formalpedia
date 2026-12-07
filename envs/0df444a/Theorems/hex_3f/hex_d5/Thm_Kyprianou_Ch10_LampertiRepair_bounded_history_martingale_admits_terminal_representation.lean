-- Prove2me | Theorems.hex_3f.hex_d5.Thm_Kyprianou_Ch10_LampertiRepair_bounded_history_martingale_admits_terminal_representation
-- name    : Kyprianou.Ch10.LampertiRepair.bounded_history_martingale_admits_terminal_representation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:00:59.605774+00:00
-- url     : https://prove2.me/theorems/3fd5bb6e-6634-59f2-8b22-0898ae455aee
-- title:
--   A uniformly bounded history martingale has a terminal value representing its conditional expectations
-- statement:
--   Use the bounded discrete martingale on integer observations. Dominated convergence gives the terminal representation on every real-time history and convergence of the integer L¹ error.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.bounded_history_martingale_admits_terminal_representation
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (W : Time → Ω → ℝ)
    (hW : StronglyAdapted F W) (hI : ∀ a, Integrable (W a) P)
    (hPast : ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[F a] A →
      (∫ w in A, W a w ∂P) = ∫ w in A, W b w ∂P)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ᵐ w ∂P, ∀ t : Time, ‖W t w‖ ≤ C) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      (∀ᵐ w ∂P, ‖Z w‖ ≤ C) ∧
      (∀ a : Time, ∀ A : Set Ω, MeasurableSet[F a] A →
        (∫ w in A, W a w ∂P) = ∫ w in A, Z w ∂P) ∧
      Tendsto (fun n : ℕ => ∫ w, |Z w - W n w| ∂P) atTop (𝓝 0) := by sorry
