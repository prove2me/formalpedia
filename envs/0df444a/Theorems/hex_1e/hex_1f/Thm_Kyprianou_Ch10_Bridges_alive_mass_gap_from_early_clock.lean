-- Prove2me | Theorems.hex_1e.hex_1f.Thm_Kyprianou_Ch10_Bridges_alive_mass_gap_from_early_clock
-- name    : Kyprianou.Ch10.Bridges.alive_mass_gap_from_early_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:38:43.687342+00:00
-- url     : https://prove2.me/theorems/1e1f0097-5f0b-59ac-b713-639f119500a1
-- title:
--   The original alive law has unit mass exactly at zero slope
-- statement:
--   The mass deficit is the small-rate limit of early clock survival divided by survival. Its limit is the nonnegative slope times the strictly positive mean capped passage time divided by the initial state.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDConditioning (expClockProduct clockObservation clockSurvival conditional survivalRatio)

theorem Kyprianou.Ch10.Bridges.alive_mass_gap_from_early_clock {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hn : ¬ SupercriticalMechanism (Mechanism.psi T)) (x t : Time) (hx : 0 < x) (ht : 0 < t)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : Tendsto (fun θ : Time => Mechanism.psi T θ / (θ : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ)) (a : Mass)
    (ha : Tendsto (fun q => survivalRatio X x t q univ)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds a)) :
    a ≤ 1 ∧ (a = 1 ↔ ρ = 0) := by sorry
