-- Prove2me | Theorems.hex_28.hex_a0.Thm_markedClockCompletedPrefixPi
-- name    : markedClockCompletedPrefixPi
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:22:24.496632+00:00
-- url     : https://prove2.me/theorems/28a05c25-0193-5acc-ae45-90cea3b623a8
-- title:
--   markedClockCompletedPrefixPi
-- statement:
--   Automatically extracted helper theorem markedClockCompletedPrefixPi from oversized parent candidate 89e40ecb82d0bdaf8db895d5e11319552dddcb8fe580c6f1ec2fbf98536a30c0.
-- source:
--   candidate-decomposition:fff58e25-fcf8-5962-a79c-442ac80fb9a8:89e40ecb82d0bdaf8db895d5e11319552dddcb8fe580c6f1ec2fbf98536a30c0

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

open Kyprianou.Ch06
theorem markedClockCompletedPrefixPi
    {Omega : Type} [MeasurableSpace Omega]
    {OmegaExt : Type} [mAmb : MeasurableSpace OmegaExt]
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (F : NNReal → MeasurableSpace Omega) (marks : Nat → OmegaExt → NNReal)
    (u : NNReal) (j : Nat) (Hc : MeasurableSpace OmegaExt)
    (hHc_def : Hc = (MeasurableSpace.comap pi (F u) ⊔
      ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom
        {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}) :
      let gen : Set (Set OmegaExt) := {s : Set OmegaExt | ∃ B0 : Set Omega, ∃ C : Fin (j + 1) → Set NNReal,
        @MeasurableSet Omega (F u) B0 ∧ (∀ i, MeasurableSet (C i)) ∧
        s = pi ⁻¹' B0 ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i}}
      let nulls : Set (Set OmegaExt) := {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}
    Hc = MeasurableSpace.generateFrom (gen ∪ nulls) ∧ IsPiSystem (gen ∪ nulls) := by sorry
