-- Prove2me | Theorems.hex_33.hex_fb.Thm_Mata2024_Bridges_rawCanonicalLegSettlement
-- name    : Mata2024.Bridges.rawCanonicalLegSettlement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:36:40.872128+00:00
-- url     : https://prove2.me/theorems/33fbc16e-afe1-5b46-87f4-8be88dcdf567
-- title:
--   Raw Canonical Leg Settlement
-- statement:
--   Raw Canonical Leg Settlement. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem Mata2024.Bridges.rawCanonicalLegSettlement (b q : ℝ) (hq : 0 < q) :
    let U := ℝ×(ℝ≥0→ℝ)
    ∃ B : ℝ≥0×U → ℝ, ∃ L R : ℝ≥0×U → ℝ≥0∞, Measurable B ∧ Measurable L ∧ Measurable R ∧
      ∀ (x : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b then Lst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max x 0
        let r (s : ℝ≥0) := if 0 < b then Rst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-x) 0
        B (T,x,Y) = x+Y T-leftLim (fun s : ℝ => l s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => r s.toNNReal) (T:ℝ) ∧
        L (T,x,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure l) ∧
        R (T,x,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure r) := by sorry
