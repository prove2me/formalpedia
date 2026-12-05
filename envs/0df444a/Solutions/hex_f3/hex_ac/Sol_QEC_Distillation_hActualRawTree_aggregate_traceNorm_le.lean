-- Prove2me | solution 1 for QEC.Distillation.hActualRawTree_aggregate_traceNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:25:27.747071+00:00
-- url     : https://prove2.me/submissions/7445baa4-b09e-4f47-86bb-b3367e17f0be

import Mathlib
import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
import Theorems.hex_fe.hex_95.Thm_QEC_Semantics_FiniteInstrument_sum_branchOperator_eq_inducedMap
import Theorems.hex_69.hex_52.Thm_QEC_Semantics_QuantumChannel_traceNorm_apply_le_of_isSymmetric
import Theorems.hex_f7.hex_55.Thm_QEC_Semantics_ThermalEncoding_tensorMap_positive
import Theorems.hex_6c.hex_10.Thm_QEC_Semantics_positivePart_positive
import Theorems.hex_f8.hex_16.Thm_QEC_Semantics_negativePart_positive
import Theorems.hex_39.hex_6a.Thm_QEC_Semantics_positivePart_sub_negativePart
import Theorems.hex_31.hex_1c.Thm_QEC_Semantics_traceNorm_eq_re_trace_of_positive
import Theorems.hex_f6.hex_2a.Thm_QEC_Semantics_traceNorm_eq_sum_parts
import Theorems.hex_59.hex_9b.Thm_QEC_Semantics_traceNorm_eq_zero_iff
import Theorems.hex_4f.hex_a5.Thm_QEC_Semantics_traceNorm_add_le
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
import Theorems.hex_b7.hex_2b.Thm_QEC_Semantics_traceNorm_nonneg
import Theorems.hex_33.hex_98.Thm_QEC_Semantics_traceNorm_smul
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ac.hex_31.Thm_QEC_Distillation_traceNorm_tensor_right_resource_le
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection

-- Adapted from https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L3919-L3932
namespace QEC.Distillation.AggregateProof

-- Universality.lean, lines 931–959
private theorem retrySyndrome_univ :
    (Finset.univ : Finset (JointSyndrome (Fin 1))) =
      {observedRetrySyndrome true, observedRetrySyndrome false} := by
  ext syndrome
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
  have hcases : syndrome = observedRetrySyndrome true ∨
      syndrome = observedRetrySyndrome false := by
    cases h : syndrome 0 with
    | positive =>
        left
        funext i
        fin_cases i
        simpa [observedRetrySyndrome, observedRetryOutcome, h]
    | negative =>
        right
        funext i
        fin_cases i
        simpa [observedRetrySyndrome, observedRetryOutcome, h]
  constructor
  · intro _
    exact hcases
  · intro _
    trivial

private theorem observedRetrySyndromes_ne :
    observedRetrySyndrome true ≠ observedRetrySyndrome false := by
  intro h
  have hzero := congrFun h 0
  simp [observedRetrySyndrome, observedRetryOutcome] at hzero

-- Universality.lean, lines 963–997
private theorem phaseBranchRaw_trace_sum
    (resource data : Operator QubitSpace) :
    LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data true) +
      LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data false) =
      LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex QubitSpace resource := by
  let input := injectedInputRaw data resource
  have hbranches :
      zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input +
        zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input =
          zzMeasurement.instrument.kraus.inducedMap input := by
    have hnotmem : observedRetrySyndrome true ∉
        ({observedRetrySyndrome false} : Finset (JointSyndrome (Fin 1))) := by
      intro hmem
      exact observedRetrySyndromes_ne (by simpa using hmem)
    rw [← zzMeasurement.instrument.sum_branchOperator_eq_inducedMap, retrySyndrome_univ,
      Finset.sum_insert hnotmem, Finset.sum_singleton]
  calc
    LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data true) +
        LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data false) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input) +
          LinearMap.trace Complex TwoQubit.TwoQubitSpace
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input) := by
          simp [phaseBranchRaw, input, oneShotPostprocess.trace_map]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.kraus.inducedMap input) := by
          rw [← map_add, hbranches]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
          exact zzMeasurement.instrument.kraus.inducedMap_trace_preserving
            (jointStabilizerKrausFamily_complete zzMeasurement.checks zzMeasurement.commute) input
    _ = LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex QubitSpace resource := by
          simp [input, injectedInputRaw, UnitaryTransport.trace_conjOperator,
            LinearMap.trace_tensorProduct']

-- Universality.lean, lines 1031–1050
private theorem injectedInputRaw_positive (data resource : Operator QubitSpace)
    (hdata : LinearMap.IsPositive data) (hresource : LinearMap.IsPositive resource) :
    LinearMap.IsPositive (injectedInputRaw data resource) := by
  unfold injectedInputRaw
  apply TwoQubit.tensorRegisterTransport.isPositive_conjOperator
  exact ThermalEncoding.tensorMap_positive data resource hdata hresource

private theorem phaseBranchRaw_positive (resource data : Operator QubitSpace)
    (hresource : LinearMap.IsPositive resource) (hdata : LinearMap.IsPositive data)
    (coin : Bool) :
    LinearMap.IsPositive (phaseBranchRaw resource data coin) := by
  unfold phaseBranchRaw
  apply oneShotPostprocess.map_positive
  apply zzMeasurement.instrument.branchOperator_positive
  exact injectedInputRaw_positive data resource hdata hresource

private theorem hPhaseRaw_positive (h : DensityOperator QubitSpace) :
    LinearMap.IsPositive (hPhaseRaw h) := by
  unfold hPhaseRaw
  exact hResourceTransport.isPositive_conjOperator h.positive

-- Universality.lean, lines 1452–1454
private theorem hPhaseRaw_trace_one (h : DensityOperator QubitSpace) :
    LinearMap.trace Complex QubitSpace (hPhaseRaw h) = 1 := by
  rw [hPhaseRaw, UnitaryTransport.trace_conjOperator, h.trace_one]

-- Universality.lean, lines 2023–2069
private theorem injectedInputRaw_add (data₁ data₂ resource : Operator QubitSpace) :
    injectedInputRaw (data₁ + data₂) resource =
      injectedInputRaw data₁ resource + injectedInputRaw data₂ resource := by
  unfold injectedInputRaw
  rw [TensorProduct.map_add_left]
  exact TwoQubit.tensorRegisterTransport.conjOperatorLinearMap.map_add _ _

private theorem injectedInputRaw_smul (scalar : Complex) (data resource : Operator QubitSpace) :
    injectedInputRaw (scalar • data) resource =
      scalar • injectedInputRaw data resource := by
  unfold injectedInputRaw
  rw [TensorProduct.map_smul_left]
  exact TwoQubit.tensorRegisterTransport.conjOperatorLinearMap.map_smul scalar _

private noncomputable def phaseBranchRawLinear (resource : Operator QubitSpace)
    (coin : Bool) :
    Operator QubitSpace →ₗ[Complex] Operator QubitSpace where
  toFun := fun data => phaseBranchRaw resource data coin
  map_add' := by
    intro data₁ data₂
    classical
    unfold phaseBranchRaw FiniteInstrument.branchOperator
    rw [injectedInputRaw_add]
    simp only [LinearMap.comp_add, LinearMap.add_comp]
    rw [← map_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  map_smul' := by
    intro scalar data
    classical
    unfold phaseBranchRaw FiniteInstrument.branchOperator
    rw [injectedInputRaw_smul]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp]
    rw [← map_smul]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp

private theorem phaseBranchRawLinear_apply (resource data : Operator QubitSpace)
    (coin : Bool) :
    phaseBranchRawLinear resource coin data = phaseBranchRaw resource data coin :=
  rfl

-- Universality.lean, lines 3271–3932
private theorem rawAggregate_append (left right : List BK05RawLeaf) :
    rawAggregate (left ++ right) = rawAggregate left + rawAggregate right := by
  simp [rawAggregate]

/-- The aggregate of one literal H retry continuation, packaged as a linear
map in its (possibly subnormalised) raw input.  Ledger and history bookkeeping
does not affect this operator-valued continuation. -/
private noncomputable def hRetryAggregateLinear
    (h : DensityOperator QubitSpace) (target : ZMod 8) :
    Nat → ZMod 8 → Operator QubitSpace →ₗ[Complex] Operator QubitSpace
  | 0, _ => LinearMap.id
  | remaining + 1, position =>
      if position = target then LinearMap.id else
        (hRetryAggregateLinear h target remaining (position + 1)).comp
            (phaseBranchRawLinear (hPhaseRaw h) true) +
        (hRetryAggregateLinear h target remaining (position - 1)).comp
            (phaseBranchRawLinear (hPhaseRaw h) false)

/-- The local linear continuation is definitionally the aggregate of the
actual retained H tree, including target and exhaustion leaves. -/
private theorem hRetryAggregateLinear_apply
    (h : DensityOperator QubitSpace) (target : ZMod 8) (remaining : Nat) :
    ∀ (position : ZMod 8) (ledger : ResourceLedger BK05ResourceToken)
      (history : List Bool) (data : Operator QubitSpace),
      hRetryAggregateLinear h target remaining position data =
        rawAggregate (hRetry h target remaining position ledger history data) := by
  induction remaining with
  | zero =>
      intro position ledger history data
      by_cases htarget : position = target <;>
        simp [hRetry, hRetryAggregateLinear, rawAggregate, htarget]
  | succ remaining ih =>
      intro position ledger history data
      by_cases htarget : position = target
      · simp [hRetry, hRetryAggregateLinear, htarget, rawAggregate]
      · rw [hRetry, if_neg htarget, rawAggregate_append]
        simp only [hRetryAggregateLinear, if_neg htarget, LinearMap.add_apply,
          LinearMap.comp_apply, phaseBranchRawLinear_apply]
        rw [ih (position + 1)
          (ledger + ({.h} : ResourceLedger BK05ResourceToken)) (true :: history),
          ih (position - 1)
            (ledger + ({.h} : ResourceLedger BK05ResourceToken)) (false :: history)]
        simp [hStepRaw]

/-- Every branch-summed H continuation maps positive raw inputs to positive
raw outputs. -/
private theorem hRetryAggregateLinear_positive
    (h : DensityOperator QubitSpace) (target : ZMod 8) :
    ∀ (remaining : Nat) (position : ZMod 8) (data : Operator QubitSpace),
      LinearMap.IsPositive data →
      LinearMap.IsPositive (hRetryAggregateLinear h target remaining position data) := by
  intro remaining
  induction remaining with
  | zero =>
      intro position data hdata
      simpa [hRetryAggregateLinear] using hdata
  | succ remaining ih =>
      intro position data hdata
      by_cases htarget : position = target
      · simpa [hRetryAggregateLinear, htarget] using hdata
      · have htrue := ih (position + 1) (phaseBranchRaw (hPhaseRaw h) data true)
          (phaseBranchRaw_positive (hPhaseRaw h) data (hPhaseRaw_positive h) hdata true)
        have hfalse := ih (position - 1) (phaseBranchRaw (hPhaseRaw h) data false)
          (phaseBranchRaw_positive (hPhaseRaw h) data (hPhaseRaw_positive h) hdata false)
        simpa [hRetryAggregateLinear, htarget, LinearMap.add_apply,
          LinearMap.comp_apply, phaseBranchRawLinear_apply] using htrue.add hfalse

/-- The operator aggregate of every literal H continuation preserves complex
trace only after its two physical branches are summed. -/
private theorem hRetryAggregateLinear_trace
    (h : DensityOperator QubitSpace) (target : ZMod 8) :
    ∀ (remaining : Nat) (position : ZMod 8) (data : Operator QubitSpace),
      LinearMap.trace Complex QubitSpace
        (hRetryAggregateLinear h target remaining position data) =
        LinearMap.trace Complex QubitSpace data := by
  intro remaining
  induction remaining with
  | zero =>
      intro position data
      simp [hRetryAggregateLinear]
  | succ remaining ih =>
      intro position data
      by_cases htarget : position = target
      · simp [hRetryAggregateLinear, htarget]
      · simp only [hRetryAggregateLinear, if_neg htarget, LinearMap.add_apply,
          LinearMap.comp_apply, phaseBranchRawLinear_apply]
        rw [map_add,
          ih (position + 1) (phaseBranchRaw (hPhaseRaw h) data true),
          ih (position - 1) (phaseBranchRaw (hPhaseRaw h) data false)]
        have hsplit := phaseBranchRaw_trace_sum (hPhaseRaw h) data
        rw [hPhaseRaw_trace_one] at hsplit
        simpa using hsplit

private noncomputable def observedBranchLinear (coin : Bool) :
    Operator TwoQubit.TwoQubitSpace →ₗ[Complex] Operator TwoQubit.TwoQubitSpace where
  toFun := fun input =>
    zzMeasurement.instrument.branchOperator (observedRetrySyndrome coin) input
  map_add' := by
    intro input₁ input₂
    classical
    unfold FiniteInstrument.branchOperator
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [LinearMap.comp_add, LinearMap.add_comp]
  map_smul' := by
    intro scalar input
    classical
    unfold FiniteInstrument.branchOperator
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [LinearMap.comp_smul, LinearMap.smul_comp]

private theorem observedBranchLinear_apply (coin : Bool)
    (input : Operator TwoQubit.TwoQubitSpace) :
    observedBranchLinear coin input =
      zzMeasurement.instrument.branchOperator (observedRetrySyndrome coin) input :=
  rfl

/-- One branch-summed physical continuation from the injection register.  The
two next maps may differ because they retain their distinct phase histories. -/
private noncomputable def phaseContinuationLinear
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace) :
    Operator TwoQubit.TwoQubitSpace →ₗ[Complex] Operator QubitSpace :=
  nextTrue.comp (oneShotPostprocess.toLinearMap.comp (observedBranchLinear true)) +
    nextFalse.comp (oneShotPostprocess.toLinearMap.comp (observedBranchLinear false))

private theorem phaseContinuationLinear_apply
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (input : Operator TwoQubit.TwoQubitSpace) :
    phaseContinuationLinear nextTrue nextFalse input =
      nextTrue (oneShotPostprocess
        (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input)) +
      nextFalse (oneShotPostprocess
        (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input)) :=
  rfl

private theorem observedBranchPostprocess_trace_sum
    (input : Operator TwoQubit.TwoQubitSpace) :
    LinearMap.trace Complex QubitSpace
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input)) +
      LinearMap.trace Complex QubitSpace
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input)) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
  have hbranches :
      zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input +
        zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input =
          zzMeasurement.instrument.kraus.inducedMap input := by
    have hnotmem : observedRetrySyndrome true ∉
        ({observedRetrySyndrome false} : Finset (JointSyndrome (Fin 1))) := by
      intro hmem
      exact observedRetrySyndromes_ne (by simpa using hmem)
    rw [← zzMeasurement.instrument.sum_branchOperator_eq_inducedMap, retrySyndrome_univ,
      Finset.sum_insert hnotmem, Finset.sum_singleton]
  calc
    LinearMap.trace Complex QubitSpace
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input)) +
      LinearMap.trace Complex QubitSpace
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input)) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input) +
          LinearMap.trace Complex TwoQubit.TwoQubitSpace
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input) := by
          simp [oneShotPostprocess.trace_map]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.kraus.inducedMap input) := by
          rw [← map_add, hbranches]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
          exact zzMeasurement.instrument.kraus.inducedMap_trace_preserving
            (jointStabilizerKrausFamily_complete zzMeasurement.checks zzMeasurement.commute) input

private theorem phaseContinuationLinear_positive
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htrue : ∀ data, LinearMap.IsPositive data → LinearMap.IsPositive (nextTrue data))
    (hfalse : ∀ data, LinearMap.IsPositive data → LinearMap.IsPositive (nextFalse data))
    (input : Operator TwoQubit.TwoQubitSpace) (hinput : LinearMap.IsPositive input) :
    LinearMap.IsPositive (phaseContinuationLinear nextTrue nextFalse input) := by
  rw [phaseContinuationLinear_apply]
  apply LinearMap.IsPositive.add
  · apply htrue
    apply oneShotPostprocess.map_positive
    exact zzMeasurement.instrument.branchOperator_positive _ hinput
  · apply hfalse
    apply oneShotPostprocess.map_positive
    exact zzMeasurement.instrument.branchOperator_positive _ hinput

private theorem phaseContinuationLinear_trace
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htrue : ∀ data,
      LinearMap.trace Complex QubitSpace (nextTrue data) =
        LinearMap.trace Complex QubitSpace data)
    (hfalse : ∀ data,
      LinearMap.trace Complex QubitSpace (nextFalse data) =
        LinearMap.trace Complex QubitSpace data)
    (input : Operator TwoQubit.TwoQubitSpace) :
    LinearMap.trace Complex QubitSpace (phaseContinuationLinear nextTrue nextFalse input) =
      LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
  rw [phaseContinuationLinear_apply, map_add, htrue, hfalse]
  exact observedBranchPostprocess_trace_sum input

/-- A branch-summed observed continuation contracts the trace norm on
self-adjoint raw inputs once both physical outcomes are retained. -/
private theorem phaseContinuationLinear_traceNorm_le
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htruePositive : ∀ data,
      LinearMap.IsPositive data → LinearMap.IsPositive (nextTrue data))
    (hfalsePositive : ∀ data,
      LinearMap.IsPositive data → LinearMap.IsPositive (nextFalse data))
    (htrueTrace : ∀ data,
      LinearMap.trace Complex QubitSpace (nextTrue data) =
        LinearMap.trace Complex QubitSpace data)
    (hfalseTrace : ∀ data,
      LinearMap.trace Complex QubitSpace (nextFalse data) =
        LinearMap.trace Complex QubitSpace data)
    (input : Operator TwoQubit.TwoQubitSpace) (hinput : input.IsSymmetric) :
    traceNorm (phaseContinuationLinear nextTrue nextFalse input) ≤ traceNorm input := by
  have hdecomp := positivePart_sub_negativePart input hinput
  have hpositive : ∀ data, LinearMap.IsPositive data →
      LinearMap.IsPositive (phaseContinuationLinear nextTrue nextFalse data) := by
    intro data hdata
    exact phaseContinuationLinear_positive nextTrue nextFalse
      htruePositive hfalsePositive data hdata
  have htrace : ∀ data,
      LinearMap.trace Complex QubitSpace (phaseContinuationLinear nextTrue nextFalse data) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace data := by
    intro data
    exact phaseContinuationLinear_trace nextTrue nextFalse htrueTrace hfalseTrace data
  calc
    traceNorm (phaseContinuationLinear nextTrue nextFalse input) =
        traceNorm (phaseContinuationLinear nextTrue nextFalse (positivePart input) -
          phaseContinuationLinear nextTrue nextFalse (negativePart input)) := by
          rw [← (phaseContinuationLinear nextTrue nextFalse).map_sub, hdecomp]
    _ ≤ traceNorm (phaseContinuationLinear nextTrue nextFalse (positivePart input)) +
        traceNorm (-phaseContinuationLinear nextTrue nextFalse (negativePart input)) := by
          simpa [sub_eq_add_neg] using traceNorm_add_le
            (phaseContinuationLinear nextTrue nextFalse (positivePart input))
            (-phaseContinuationLinear nextTrue nextFalse (negativePart input))
    _ = traceNorm (phaseContinuationLinear nextTrue nextFalse (positivePart input)) +
        traceNorm (phaseContinuationLinear nextTrue nextFalse (negativePart input)) := by
          rw [traceNorm_neg]
    _ = Complex.re (LinearMap.trace Complex QubitSpace
          (phaseContinuationLinear nextTrue nextFalse (positivePart input))) +
        Complex.re (LinearMap.trace Complex QubitSpace
          (phaseContinuationLinear nextTrue nextFalse (negativePart input))) := by
          rw [traceNorm_eq_re_trace_of_positive _
              (hpositive _ (positivePart_positive input)),
            traceNorm_eq_re_trace_of_positive _
              (hpositive _ (negativePart_positive input))]
    _ = Complex.re (LinearMap.trace Complex TwoQubit.TwoQubitSpace (positivePart input)) +
        Complex.re (LinearMap.trace Complex TwoQubit.TwoQubitSpace (negativePart input)) := by
          rw [htrace, htrace]
    _ = traceNorm (positivePart input) + traceNorm (negativePart input) := by
          rw [traceNorm_eq_re_trace_of_positive _ (positivePart_positive input),
            traceNorm_eq_re_trace_of_positive _ (negativePart_positive input)]
    _ = traceNorm input := (traceNorm_eq_sum_parts input hinput).symm

/-- The fixed-resource tensor estimate is homogeneous in a positive raw data
factor, so recursive subnormalised H branches keep their trace scale. -/
private theorem traceNorm_tensor_right_resource_le_raw
    (data : Operator QubitSpace) (hdata : LinearMap.IsPositive data)
    (resource ideal : DensityOperator QubitSpace) :
    traceNorm
      (TensorProduct.map data resource.toOperator -
        TensorProduct.map data ideal.toOperator) ≤
      (LinearMap.trace Complex QubitSpace data).re *
        traceNorm (resource.toOperator - ideal.toOperator) := by
  let scale : Real := (LinearMap.trace Complex QubitSpace data).re
  have hscale_nonneg : 0 ≤ scale := by
    exact (Complex.nonneg_iff.mp hdata.trace_nonneg).1
  by_cases hscale : scale = 0
  · have hnorm : traceNorm data = 0 := by
      rw [traceNorm_eq_re_trace_of_positive data hdata]
      exact hscale
    have hzero : data = 0 := (traceNorm_eq_zero_iff data).mp hnorm
    subst data
    have htensorTraceNormZero :
        traceNorm (0 : Operator (CompositeSystem QubitSpace QubitSpace)) = 0 :=
      (traceNorm_eq_zero_iff 0).mpr rfl
    rw [TensorProduct.map_zero_left, TensorProduct.map_zero_left]
    change traceNorm (0 - 0) ≤ (LinearMap.trace Complex QubitSpace 0).re *
      traceNorm (resource.toOperator - ideal.toOperator)
    simp only [zero_sub, map_zero, Complex.zero_re, zero_mul]
    simpa using (le_of_eq htensorTraceNormZero)
  · have htrace : LinearMap.trace Complex QubitSpace data = (scale : Complex) := by
      apply Complex.ext
      · rfl
      · simpa using (Complex.nonneg_iff.mp hdata.trace_nonneg).2.symm
    let normalized : DensityOperator QubitSpace :=
      { toOperator := ((scale⁻¹ : Real) : Complex) • data
        positive := by
          apply hdata.smul_of_nonneg
          exact_mod_cast inv_nonneg.mpr hscale_nonneg
        trace_one := by
          rw [map_smul, htrace]
          simp only [smul_eq_mul]
          norm_cast
          exact inv_mul_cancel₀ hscale }
    have hdata_eq : data = (scale : Complex) • normalized.toOperator := by
      change data = (scale : Complex) • (((scale⁻¹ : Real) : Complex) • data)
      rw [← mul_smul]
      norm_cast
      rw [mul_inv_cancel₀ hscale, one_smul]
    have hresource : TensorProduct.map data resource.toOperator =
        (scale : Complex) • TensorProduct.map normalized.toOperator resource.toOperator := by
      rw [hdata_eq, TensorProduct.map_smul_left]
    have hideal : TensorProduct.map data ideal.toOperator =
        (scale : Complex) • TensorProduct.map normalized.toOperator ideal.toOperator := by
      rw [hdata_eq, TensorProduct.map_smul_left]
    calc
      traceNorm
          (TensorProduct.map data resource.toOperator -
            TensorProduct.map data ideal.toOperator) =
          traceNorm ((scale : Complex) •
            (TensorProduct.map normalized.toOperator resource.toOperator -
              TensorProduct.map normalized.toOperator ideal.toOperator)) := by
            rw [hresource, hideal]
            rw [smul_sub]
      _ = scale * traceNorm
          (TensorProduct.map normalized.toOperator resource.toOperator -
            TensorProduct.map normalized.toOperator ideal.toOperator) := by
            rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hscale_nonneg]
      _ ≤ scale * traceNorm (resource.toOperator - ideal.toOperator) := by
            exact mul_le_mul_of_nonneg_left
              (traceNorm_tensor_right_resource_le normalized resource ideal) hscale_nonneg
      _ = (LinearMap.trace Complex QubitSpace data).re *
          traceNorm (resource.toOperator - ideal.toOperator) := by
            rfl

private theorem injectedInputRaw_hResource_difference_le
    (h : DensityOperator QubitSpace) (data : Operator QubitSpace)
    (hdata : LinearMap.IsPositive data) :
    traceNorm
      (injectedInputRaw data (hPhaseRaw h) -
        injectedInputRaw data (hPhaseRaw hMagicState)) ≤
      (LinearMap.trace Complex QubitSpace data).re *
        traceNorm (h.toOperator - hMagicState.toOperator) := by
  let hFrame := hResourceTransport.conjDensity h
  let idealFrame := hResourceTransport.conjDensity hMagicState
  have hhFrame : hFrame.toOperator = hPhaseRaw h := by
    exact UnitaryTransport.conjDensity_toOperator _ _
  have hidealFrame : idealFrame.toOperator = hPhaseRaw hMagicState := by
    exact UnitaryTransport.conjDensity_toOperator _ _
  have hdataTrace : 0 ≤ (LinearMap.trace Complex QubitSpace data).re := by
    exact (Complex.nonneg_iff.mp hdata.trace_nonneg).1
  have htensorPositive : LinearMap.IsPositive
      (TensorProduct.map data hFrame.toOperator) := by
    exact ThermalEncoding.tensorMap_positive data hFrame.toOperator hdata hFrame.positive
  have hidealTensorPositive : LinearMap.IsPositive
      (TensorProduct.map data idealFrame.toOperator) := by
    exact ThermalEncoding.tensorMap_positive data idealFrame.toOperator hdata idealFrame.positive
  have htensorSymmetric :
      (TensorProduct.map data hFrame.toOperator -
        TensorProduct.map data idealFrame.toOperator).IsSymmetric :=
    htensorPositive.isSymmetric.sub hidealTensorPositive.isSymmetric
  have hresourceSymmetric :
      (h.toOperator - hMagicState.toOperator).IsSymmetric :=
    h.positive.isSymmetric.sub hMagicState.positive.isSymmetric
  have hframeTransport :
      traceNorm (hFrame.toOperator - idealFrame.toOperator) ≤
        traceNorm (h.toOperator - hMagicState.toOperator) := by
    change traceNorm
        (hResourceTransport.conjOperator h.toOperator -
          hResourceTransport.conjOperator hMagicState.toOperator) ≤ _
    simp only [← UnitaryTransport.conjOperatorLinearMap_apply]
    rw [← hResourceTransport.conjOperatorLinearMap.map_sub]
    exact (QuantumChannel.unitaryConj hResourceTransport).traceNorm_apply_le_of_isSymmetric
      _ hresourceSymmetric
  calc
    traceNorm
        (injectedInputRaw data (hPhaseRaw h) -
          injectedInputRaw data (hPhaseRaw hMagicState)) =
        traceNorm
          (TwoQubit.tensorRegisterTransport.conjOperator
            (TensorProduct.map data hFrame.toOperator) -
            TwoQubit.tensorRegisterTransport.conjOperator
              (TensorProduct.map data idealFrame.toOperator)) := by
          rw [hhFrame, hidealFrame]
          rfl
    _ ≤ traceNorm
          (TensorProduct.map data hFrame.toOperator -
            TensorProduct.map data idealFrame.toOperator) := by
          simp only [← UnitaryTransport.conjOperatorLinearMap_apply]
          rw [← TwoQubit.tensorRegisterTransport.conjOperatorLinearMap.map_sub]
          exact QuantumChannel.traceNorm_apply_le_of_isSymmetric
            (QuantumChannel.unitaryConj TwoQubit.tensorRegisterTransport)
            _ htensorSymmetric
    _ ≤ (LinearMap.trace Complex QubitSpace data).re *
          traceNorm (hFrame.toOperator - idealFrame.toOperator) :=
      traceNorm_tensor_right_resource_le_raw data hdata hFrame idealFrame
    _ ≤ (LinearMap.trace Complex QubitSpace data).re *
          traceNorm (h.toOperator - hMagicState.toOperator) :=
      mul_le_mul_of_nonneg_left hframeTransport hdataTrace

/-- Replacing the H resource in a literal branch-summed retry continuation is
charged once per remaining physical phase site, never once per terminal leaf. -/
private theorem hRetryAggregate_stable
    (h : DensityOperator QubitSpace) (target : ZMod 8) (remaining : Nat) :
    ∀ (position : ZMod 8) (data : Operator QubitSpace),
      LinearMap.IsPositive data →
      traceNorm
        (hRetryAggregateLinear h target remaining position data -
          hRetryAggregateLinear hMagicState target remaining position data) ≤
        (remaining : Real) * (LinearMap.trace Complex QubitSpace data).re *
          traceNorm (h.toOperator - hMagicState.toOperator) := by
  induction remaining with
  | zero =>
      intro position data hdata
      have hzero : traceNorm (0 : Operator QubitSpace) = 0 :=
        (traceNorm_eq_zero_iff 0).mpr rfl
      simp [hRetryAggregateLinear, hzero]
  | succ remaining ih =>
      intro position data hdata
      by_cases htarget : position = target
      · have htrace : 0 ≤ (LinearMap.trace Complex QubitSpace data).re :=
          (Complex.nonneg_iff.mp hdata.trace_nonneg).1
        have hright : 0 ≤ (remaining + 1 : Real) *
            (LinearMap.trace Complex QubitSpace data).re *
              traceNorm (h.toOperator - hMagicState.toOperator) := by
          exact mul_nonneg (mul_nonneg (by positivity) htrace) (traceNorm_nonneg _)
        have hzero : traceNorm (0 : Operator QubitSpace) = 0 :=
          (traceNorm_eq_zero_iff 0).mpr rfl
        simpa [hRetryAggregateLinear, htarget, hzero] using hright
      · have htruePositive : LinearMap.IsPositive
            (phaseBranchRaw (hPhaseRaw h) data true) :=
          phaseBranchRaw_positive (hPhaseRaw h) data (hPhaseRaw_positive h) hdata true
        have hfalsePositive : LinearMap.IsPositive
            (phaseBranchRaw (hPhaseRaw h) data false) :=
          phaseBranchRaw_positive (hPhaseRaw h) data (hPhaseRaw_positive h) hdata false
        have hbranchTrace := congrArg Complex.re
          (phaseBranchRaw_trace_sum (hPhaseRaw h) data)
        rw [hPhaseRaw_trace_one] at hbranchTrace
        have hbranchTraceReal :
            (LinearMap.trace Complex QubitSpace
                (phaseBranchRaw (hPhaseRaw h) data true)).re +
              (LinearMap.trace Complex QubitSpace
                (phaseBranchRaw (hPhaseRaw h) data false)).re =
              (LinearMap.trace Complex QubitSpace data).re := by
          simpa [Complex.add_re] using hbranchTrace
        have hinputPositive : LinearMap.IsPositive
            (injectedInputRaw data (hPhaseRaw h)) :=
          injectedInputRaw_positive data (hPhaseRaw h) hdata (hPhaseRaw_positive h)
        have hidealInputPositive : LinearMap.IsPositive
            (injectedInputRaw data (hPhaseRaw hMagicState)) :=
          injectedInputRaw_positive data (hPhaseRaw hMagicState) hdata
            (hPhaseRaw_positive hMagicState)
        have hinputSymmetric :
            (injectedInputRaw data (hPhaseRaw h) -
              injectedInputRaw data (hPhaseRaw hMagicState)).IsSymmetric :=
          hinputPositive.isSymmetric.sub hidealInputPositive.isSymmetric
        have hactual :
            hRetryAggregateLinear h target (remaining + 1) position data =
              phaseContinuationLinear
                (hRetryAggregateLinear h target remaining (position + 1))
                (hRetryAggregateLinear h target remaining (position - 1))
                (injectedInputRaw data (hPhaseRaw h)) := by
          simp [hRetryAggregateLinear, htarget, phaseContinuationLinear,
            observedBranchLinear_apply, phaseBranchRawLinear_apply, phaseBranchRaw]
        have hideal :
            hRetryAggregateLinear hMagicState target (remaining + 1) position data =
              phaseContinuationLinear
                (hRetryAggregateLinear hMagicState target remaining (position + 1))
                (hRetryAggregateLinear hMagicState target remaining (position - 1))
                (injectedInputRaw data (hPhaseRaw hMagicState)) := by
          simp [hRetryAggregateLinear, htarget, phaseContinuationLinear,
            observedBranchLinear_apply, phaseBranchRawLinear_apply, phaseBranchRaw]
        have hfuture :
            traceNorm
              (phaseContinuationLinear
                  (hRetryAggregateLinear h target remaining (position + 1))
                  (hRetryAggregateLinear h target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h)) -
                phaseContinuationLinear
                  (hRetryAggregateLinear hMagicState target remaining (position + 1))
                  (hRetryAggregateLinear hMagicState target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h))) ≤
              (remaining : Real) * (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (h.toOperator - hMagicState.toOperator) := by
          change traceNorm
              (hRetryAggregateLinear h target remaining (position + 1)
                  (phaseBranchRaw (hPhaseRaw h) data true) +
                hRetryAggregateLinear h target remaining (position - 1)
                  (phaseBranchRaw (hPhaseRaw h) data false) -
                (hRetryAggregateLinear hMagicState target remaining (position + 1)
                    (phaseBranchRaw (hPhaseRaw h) data true) +
                  hRetryAggregateLinear hMagicState target remaining (position - 1)
                    (phaseBranchRaw (hPhaseRaw h) data false))) ≤ _
          calc
            traceNorm
                (hRetryAggregateLinear h target remaining (position + 1)
                    (phaseBranchRaw (hPhaseRaw h) data true) +
                  hRetryAggregateLinear h target remaining (position - 1)
                    (phaseBranchRaw (hPhaseRaw h) data false) -
                  (hRetryAggregateLinear hMagicState target remaining (position + 1)
                      (phaseBranchRaw (hPhaseRaw h) data true) +
                    hRetryAggregateLinear hMagicState target remaining (position - 1)
                      (phaseBranchRaw (hPhaseRaw h) data false))) =
                traceNorm
                  ((hRetryAggregateLinear h target remaining (position + 1)
                      (phaseBranchRaw (hPhaseRaw h) data true) -
                    hRetryAggregateLinear hMagicState target remaining (position + 1)
                      (phaseBranchRaw (hPhaseRaw h) data true)) +
                    (hRetryAggregateLinear h target remaining (position - 1)
                      (phaseBranchRaw (hPhaseRaw h) data false) -
                    hRetryAggregateLinear hMagicState target remaining (position - 1)
                      (phaseBranchRaw (hPhaseRaw h) data false))) := by
                    congr 1
                    module
            _ ≤ traceNorm
                (hRetryAggregateLinear h target remaining (position + 1)
                    (phaseBranchRaw (hPhaseRaw h) data true) -
                  hRetryAggregateLinear hMagicState target remaining (position + 1)
                    (phaseBranchRaw (hPhaseRaw h) data true)) +
                traceNorm
                  (hRetryAggregateLinear h target remaining (position - 1)
                    (phaseBranchRaw (hPhaseRaw h) data false) -
                  hRetryAggregateLinear hMagicState target remaining (position - 1)
                    (phaseBranchRaw (hPhaseRaw h) data false)) :=
              traceNorm_add_le _ _
            _ ≤ (remaining : Real) *
                  (LinearMap.trace Complex QubitSpace
                    (phaseBranchRaw (hPhaseRaw h) data true)).re *
                    traceNorm (h.toOperator - hMagicState.toOperator) +
                (remaining : Real) *
                  (LinearMap.trace Complex QubitSpace
                    (phaseBranchRaw (hPhaseRaw h) data false)).re *
                    traceNorm (h.toOperator - hMagicState.toOperator) := by
              apply add_le_add
              · exact ih (position + 1) (phaseBranchRaw (hPhaseRaw h) data true)
                  htruePositive
              · exact ih (position - 1) (phaseBranchRaw (hPhaseRaw h) data false)
                  hfalsePositive
            _ = (remaining : Real) * (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (h.toOperator - hMagicState.toOperator) := by
              rw [← hbranchTraceReal]
              ring
        have hcurrent :
            traceNorm
              (phaseContinuationLinear
                  (hRetryAggregateLinear hMagicState target remaining (position + 1))
                  (hRetryAggregateLinear hMagicState target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h) -
                    injectedInputRaw data (hPhaseRaw hMagicState))) ≤
              (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (h.toOperator - hMagicState.toOperator) := by
          calc
            traceNorm
                (phaseContinuationLinear
                    (hRetryAggregateLinear hMagicState target remaining (position + 1))
                    (hRetryAggregateLinear hMagicState target remaining (position - 1))
                    (injectedInputRaw data (hPhaseRaw h) -
                      injectedInputRaw data (hPhaseRaw hMagicState))) ≤
                traceNorm
                  (injectedInputRaw data (hPhaseRaw h) -
                    injectedInputRaw data (hPhaseRaw hMagicState)) := by
                exact phaseContinuationLinear_traceNorm_le
                  (hRetryAggregateLinear hMagicState target remaining (position + 1))
                  (hRetryAggregateLinear hMagicState target remaining (position - 1))
                  (fun raw hraw => hRetryAggregateLinear_positive hMagicState target
                    remaining (position + 1) raw hraw)
                  (fun raw hraw => hRetryAggregateLinear_positive hMagicState target
                    remaining (position - 1) raw hraw)
                  (fun raw => hRetryAggregateLinear_trace hMagicState target
                    remaining (position + 1) raw)
                  (fun raw => hRetryAggregateLinear_trace hMagicState target
                    remaining (position - 1) raw)
                  _ hinputSymmetric
            _ ≤ (LinearMap.trace Complex QubitSpace data).re *
                  traceNorm (h.toOperator - hMagicState.toOperator) :=
              injectedInputRaw_hResource_difference_le h data hdata
        rw [hactual, hideal]
        have htele :
            phaseContinuationLinear
                (hRetryAggregateLinear h target remaining (position + 1))
                (hRetryAggregateLinear h target remaining (position - 1))
                (injectedInputRaw data (hPhaseRaw h)) -
              phaseContinuationLinear
                (hRetryAggregateLinear hMagicState target remaining (position + 1))
                (hRetryAggregateLinear hMagicState target remaining (position - 1))
                (injectedInputRaw data (hPhaseRaw hMagicState)) =
              (phaseContinuationLinear
                  (hRetryAggregateLinear h target remaining (position + 1))
                  (hRetryAggregateLinear h target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h)) -
                phaseContinuationLinear
                  (hRetryAggregateLinear hMagicState target remaining (position + 1))
                  (hRetryAggregateLinear hMagicState target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h))) +
                phaseContinuationLinear
                  (hRetryAggregateLinear hMagicState target remaining (position + 1))
                  (hRetryAggregateLinear hMagicState target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h) -
                    injectedInputRaw data (hPhaseRaw hMagicState)) := by
              rw [(phaseContinuationLinear
                (hRetryAggregateLinear hMagicState target remaining (position + 1))
                (hRetryAggregateLinear hMagicState target remaining (position - 1))).map_sub]
              module
        rw [htele]
        calc
          traceNorm
              ((phaseContinuationLinear
                  (hRetryAggregateLinear h target remaining (position + 1))
                  (hRetryAggregateLinear h target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h)) -
                phaseContinuationLinear
                  (hRetryAggregateLinear hMagicState target remaining (position + 1))
                  (hRetryAggregateLinear hMagicState target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h))) +
                phaseContinuationLinear
                  (hRetryAggregateLinear hMagicState target remaining (position + 1))
                  (hRetryAggregateLinear hMagicState target remaining (position - 1))
                  (injectedInputRaw data (hPhaseRaw h) -
                    injectedInputRaw data (hPhaseRaw hMagicState))) ≤
              traceNorm
                (phaseContinuationLinear
                    (hRetryAggregateLinear h target remaining (position + 1))
                    (hRetryAggregateLinear h target remaining (position - 1))
                    (injectedInputRaw data (hPhaseRaw h)) -
                  phaseContinuationLinear
                    (hRetryAggregateLinear hMagicState target remaining (position + 1))
                    (hRetryAggregateLinear hMagicState target remaining (position - 1))
                    (injectedInputRaw data (hPhaseRaw h))) +
                traceNorm
                  (phaseContinuationLinear
                    (hRetryAggregateLinear hMagicState target remaining (position + 1))
                    (hRetryAggregateLinear hMagicState target remaining (position - 1))
                    (injectedInputRaw data (hPhaseRaw h) -
                      injectedInputRaw data (hPhaseRaw hMagicState))) :=
            traceNorm_add_le _ _
          _ ≤
              (remaining : Real) * (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (h.toOperator - hMagicState.toOperator) +
                (LinearMap.trace Complex QubitSpace data).re *
                  traceNorm (h.toOperator - hMagicState.toOperator) :=
            add_le_add hfuture hcurrent
          _ = ((remaining + 1 : Nat) : Real) *
              (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (h.toOperator - hMagicState.toOperator) := by
            push_cast
            ring

/-- The actual unconditioned H retry aggregate changes by at most one H
resource trace distance per order-eight phase site. -/
theorem _root_.solution
    (h : DensityOperator QubitSpace) (target : ZMod 8)
    (blocks : Nat) (rho : DensityOperator QubitSpace) :
    traceNorm
      (rawAggregate (hActualRawTree h target blocks rho) -
        rawAggregate (hActualRawTree hMagicState target blocks rho)) ≤
      (8 * blocks : Real) * traceNorm (h.toOperator - hMagicState.toOperator) := by
  change traceNorm
      (rawAggregate (hRetry h target (8 * blocks) 0 0 [] rho.toOperator) -
        rawAggregate (hRetry hMagicState target (8 * blocks) 0 0 [] rho.toOperator)) ≤ _
  rw [← hRetryAggregateLinear_apply h target (8 * blocks) 0 0 [] rho.toOperator,
    ← hRetryAggregateLinear_apply hMagicState target (8 * blocks) 0 0 [] rho.toOperator]
  have hstable := hRetryAggregate_stable h target (8 * blocks) 0 rho.toOperator rho.positive
  simpa [rho.trace_one] using hstable

end QEC.Distillation.AggregateProof
