-- Prove2me | Theorems.hex_3e.hex_0c.Thm_Kyprianou_Ch09_B1_sourceRussianGamePremiumAndAllStopsV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGamePremiumAndAllStopsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:57:30.733496+00:00
-- url     : https://prove2.me/theorems/3e0cf987-5f21-5cfc-9864-864edd76c92e
-- title:
--   Sharp Russian game premium and rewards at arbitrary holder stops
-- statement:
--   The tilted scale monotonicity bounds the maximum Russian premium at zero drawdown. Separately, any nonnegative ordinary reward upper bound for almost-surely finite holder stops extends to arbitrary holder stops.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

theorem Kyprianou.Ch09.B1.sourceRussianGamePremiumAndAllStopsV1 :
    (∀ (q a θ : ℝ) (W : ℝ → ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hθ : 1 ≤ θ) (hWc : ContinuousOn W (Ici 0)) (hWp : ∀ u ≥ 0, 0 ≤ W u)
    (hTilt : MonotoneOn (fun u => Real.exp (-θ*u)*W u) (Ici 0)),
    ∀ y ≥ 0, Real.exp y ≤ Real.exp y * scaleZ q W (a-y) ∧
      Real.exp y * scaleZ q W (a-y) ≤ Real.exp y + (scaleZ q W a - 1)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x v : ℝ) (hv : 0 ≤ v)
    (hI : ∀ τ, AdmissibleStop F τ → Integrable (russianGain X q x τ) P)
    (hU : ∀ τ, AdmissibleFiniteStop P F τ →
      (∫ w, russianGain X q x τ w ∂P) ≤ v),
    ∀ τ, AdmissibleStop F τ → (∫ w, russianGain X q x τ w ∂P) ≤ v) := by sorry
