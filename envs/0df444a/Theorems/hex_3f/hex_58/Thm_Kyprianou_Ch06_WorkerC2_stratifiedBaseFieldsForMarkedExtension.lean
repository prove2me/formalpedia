-- Prove2me | Theorems.hex_3f.hex_58.Thm_Kyprianou_Ch06_WorkerC2_stratifiedBaseFieldsForMarkedExtension
-- name    : Kyprianou.Ch06.WorkerC2.stratifiedBaseFieldsForMarkedExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T03:39:12.505156+00:00
-- url     : https://prove2.me/theorems/3f58e827-1793-5d78-af1b-4028e3b7e44d
-- title:
--   Stratified coarse base fields for marked extension
-- statement:
--   Product extension with coarse stratified base fields: independent exponential marks plus base pullback plus first-j marks plus null-or-conull completion, monotone in both indices, dominated, complete, with count and mark measurability for the stratified filtration input.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; decomposition of WorkerC.irregularMarkedLocalTimeExtension field construction (H) for E150 split, reusing completeProductMarkExtension.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_69.hex_e7.Thm_Kyprianou_Ch06_WorkerC2_completeProductMarkExtension
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.stratifiedBaseFieldsForMarkedExtension {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F) (lambda : Real) (hl : 0 < lambda) (N : NNReal → Omega → Nat) (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (N t)) : ∃ (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt), letI : MeasurableSpace OmegaExt := mExt; ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega) (marks : Nat → OmegaExt → NNReal) (H : NNReal → Nat → MeasurableSpace OmegaExt), IsProbabilityMeasure Q ∧ Q.IsComplete ∧ Measurable pi ∧ Measure.map pi Q = P ∧ (∀ i, Measurable (marks i)) ∧ (∀ j, Monotone (fun t => H t j)) ∧ (∀ t, Monotone (H t)) ∧ (∀ t j, H t j ≤ mExt) ∧ (∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A) ∧ (∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (fun z => N t (pi z))) ∧ (∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i)) := by sorry
