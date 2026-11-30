-- Prove2me | Theorems.hex_39.hex_12.Thm_Kyprianou_Ch06_WorkerC1_regenerativeFlatClockExactSupport
-- name    : Kyprianou.Ch06.WorkerC1.regenerativeFlatClockExactSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:16:11.296131+00:00
-- url     : https://prove2.me/theorems/391291b3-c98f-5389-afca-99d3205ab1cc
-- title:
--   A nontrivial flat regenerative continuous clock has exact maximum-contact support
-- statement:
--   If an adapted continuous increasing nontrivial clock starts at zero, is flat on contact-free intervals and satisfies stopped triple regeneration, then its Stieltjes support is the closure of the actual maximum contacts.
-- source:
--   Kyprianou (2006), Theorem 6.7; Kingman/Bertoin regenerative-set normalised delayed contact construction.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.regenerativeFlatClockExactSupport
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      MeasurableSet[F t] A)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, Measurable[F t] (L t))
    (hPaths : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧
      Monotone (fun t => L t w) ∧ L 0 w = 0 ∧
      ∀ a b : NNReal, a ≤ b →
        MaximumContactTimes X w ∩ Ioc a b = ∅ → L a w = L b w)
    (hNontrivial : ∃ t, 0 < P {w | L t w ≠ 0})
    (hReg : LocalTimeRegeneration P F X L) :
    ∀ᵐ w ∂P, HasLocalTimeSupportAtMaximum X L w := by
  sorry
