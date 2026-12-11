-- Prove2me | Theorems.hex_1d.hex_01.Thm_Mata2024_Bridges_singleBarrierStoppedCashMean
-- name    : Mata2024.Bridges.singleBarrierStoppedCashMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:36:23.40948+00:00
-- url     : https://prove2.me/theorems/1d013656-ed28-57eb-9dc4-64eb06de81c6
-- title:
--   Single Barrier Stopped Cash Mean
-- statement:
--   Single Barrier Stopped Cash Mean. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.singleBarrierStoppedCashMean {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x q r : ℝ) (hb : Eligible M b) (hr : 0 < r)
    (L R : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞) (hmL : Measurable L) (hmR : Measurable R)
    (h : ∀ (u : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else u+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b then Lst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max u 0
        let r (s : ℝ≥0) := if 0 < b then Rst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-u) 0
        L (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure l) ∧
        R (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure r)) :
    let Tlaw := (expMeasure r).map Real.toNNReal
    let Dlaw := P.map (fun ω t => M.X t ω)
    (∫⁻ (p : ℝ≥0×(ℝ≥0→ℝ)),L (p.1,x,p.2) ∂Tlaw.prod Dlaw) = dividendNPV P (q+r) (barrier M b x) ∧
    (∫⁻ (p : ℝ≥0×(ℝ≥0→ℝ)),R (p.1,x,p.2) ∂Tlaw.prod Dlaw) = injectionNPV P (q+r) (barrier M b x) := by sorry
