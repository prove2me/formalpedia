-- Prove2me | Theorems.hex_32.hex_4a.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_at_infinity
-- name    : Kyprianou.Ch10.Grey.population_entrance_cumulant_at_infinity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:37:05.412966+00:00
-- url     : https://prove2.me/theorems/324a266f-52a2-5241-9345-f6d44aa89aa4
-- title:
--   The non-supercritical Grey entrance cumulant tends to zero from above
-- statement:
--   Actual eventual extinction gives zero-mass probability tending to one. The positive first moment keeps that probability below one at any finite time. The negative logarithm then tends to zero through positive values.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinction extinctionProbability)

theorem Kyprianou.Ch10.Grey.population_entrance_cumulant_at_infinity {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y) (hY : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (hGrey : GreyAtInfinity T)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ) :
    let p := fun t : Time => Y.law 1 {w | Y.process t w = 0}
    let v := fun t : Time => Real.toNNReal (-Real.log ((p t).toReal))
    Tendsto v atTop (nhdsWithin (0 : Time) (Ioi 0)) ∧ ∀ᶠ t in atTop, 0 < p t := by sorry
