-- Prove2me | Theorems.hex_10.hex_f2.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_driver_specifications_part
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_dense_driver_specifications_part
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T00:28:41.449554+00:00
-- url     : https://prove2.me/theorems/10f2bc24-246b-5df9-9dbf-96caeef7a0fb
-- title:
--   The installed execution implies the dense unweighted scheduler
-- statement:
--   The verified reference sampler, resource bounds, and failure estimates turn an installed checkpoint execution into the dense case of Lemma 5.9.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal

open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_dense_driver_specifications_part :
  (∀ (C K samplingK exponent : ℕ) (confidence : ℝ)
    (positiveC : 1 ≤ C) (positiveK : 1 ≤ K),
    ∃ sizeRate workRate : ℝ, 0 < sizeRate ∧ 0 < workRate ∧
      ∀ labels m birth : ℕ, max 2 birth ≤ (max 2 m)^exponent → ∀ ε : ℝ, 0 < ε →
        let b := capacityBits (max 2 m)
        let B := RAMImplementation.sampledTransferBounds (samplingK*b^2) ((b : ℝ)*confidence)
        let η := schedulerAccuracy C (schedulerConductance K m) ε
        let rate := ⌈workRate*logCapacity m^88*ε⁻¹^4⌉₊
        sizeBudget B labels birth η ≤ sizeRate*logCapacity m^4*η⁻¹^2*labels ∧
        initBudget B labels birth η ≤ (rate : ℝ)*(2+labels+birth) ∧
        ∀ j : ℕ, updateBudget B birth j η ≤ (rate : ℝ)*(j+1)) ∧
  (∀ (scheduled : ℕ → ℕ → ℕ → ℕ → OnlineProgram → OnlineProgram)
    (reference : BernsteinSamplerReference)
    (execution : ∀ (h : ℕ) (c : ℝ), 0 < c → ∀ (P : OnlineProgram) (C K : ℕ),
      1 ≤ C → 1 ≤ K → SchedulerDecomposerGuarantee P C K h (c+1) →
      ∃ d : ℕ, ∃ dPos : 1 ≤ d, ∀ samplingK : ℕ, 1 ≤ samplingK →
        ∃ (B : ResourceBounds) (sizeRate : ℝ), PositiveBounds B ∧ 0 ≤ sizeRate ∧
          ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
            0 < n → n < m → 0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m →
            WeightBound 0 n G → UnweightedInput G → T ≤ (n+m+2)^h → Measurable S →
            let slots := bernsteinSlotCount d m
            let root := bernsteinRootSlot d m dPos
            let φ := schedulerConductance K m
            let η := schedulerAccuracy C φ ε
            let A := sizeRate*logCapacity m^4*η⁻¹^2
            let sampler := configurableAdditiveProgram 2000 2001
            let program := scheduled C K samplingK d P
            let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
            let coordinator := entry+schedulerBodyLength P+schedulerBodyLength sampler
            let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry P sampler)
              (schedulerRegisters P sampler) schedulerRetireHandler schedulerReconcileHandler
            let pieceEntry := entry+schedulerBodyLength P
            A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε ∧
            ∀ tapes : Fin (slots+1) → BucketTape,
              (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
              SuccessfulDecomposition P C φ n m T G
                (schedulerInducedStrategy slots coordinator loc.child loc.resume program n m T ε G S tapes root)
                (tapes root) →
              (∀ slot, tapes ∉ bernsteinChildBad slots pieceEntry coordinator loc.child loc.resume samplingK
                n m T program ε (c+1+(d : ℝ)) η G S slot) →
              Nonempty (BernsteinFramePath slots program B C φ ε A n m T G S tapes)),
    BernsteinScheduledDriver scheduled) ∧
  (∀ (reference : BernsteinSamplerReference)
    (run : BernsteinInitializedExecution),
    BernsteinScheduledDriver bernsteinInitializedSchedulerProgram) ∧
  (∀ (reference : BernsteinSamplerReference)
    (execution : BernsteinInitializedExecution),
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler) := by sorry

end AdaptiveRefresh.Main.Reduction
