-- Prove2me | Theorems.hex_3f.hex_54.Thm_Mata2024_Bridges_singleBarrierContinuationMean
-- name    : Mata2024.Bridges.singleBarrierContinuationMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:59.023405+00:00
-- url     : https://prove2.me/theorems/3f546eff-bfd1-5ac4-8474-e06501e54544
-- title:
--   Single Barrier Continuation Mean
-- statement:
--   Single Barrier Continuation Mean. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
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
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.singleBarrierContinuationMean {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x q r : ℝ) (hb : Eligible M b) (hr : 0 < r)
    (J : Measure ℝ) [IsProbabilityMeasure J] (w : ℝ→ℝ) (hmw : Measurable w)
    (B : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (hmB : Measurable B)
    (hB : ∀ (u : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else u+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b then Lst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max u 0
        let r (s : ℝ≥0) := if 0 < b then Rst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-u) 0
        B (T,u,Y) = u+Y T-leftLim (fun s : ℝ => l s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => r s.toNNReal) (T:ℝ)) :
    let Tlaw := (expMeasure r).map Real.toNNReal
    let Dlaw := P.map (fun ω t => M.X t ω)
    let g (p : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := w (B (p.1,x,p.2.1)+p.2.2)
    Integrable (fun p => Real.exp (-q*(p.1:ℝ))*g p) (Tlaw.prod (Dlaw.prod J)) →
    let U (t : ℝ) (ω : Ω) := Real.exp (-(q+r)*t) *
      (∫ z, w (reserve M x (barrier M b x) t.toNNReal ω+z) ∂J)
    ((∫ p,Real.exp (-q*(p.1:ℝ))*g p ∂Tlaw.prod (Dlaw.prod J)) =
      r*fullOccupation M (q+r) x (barrier M b x) (fun u => ∫ z,w (u+z) ∂J)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun t => U t ω) (Ici (0:ℝ))) ∧
    Integrable (fun ω => ∫ t in Ici (0:ℝ),U t ω) P := by sorry
