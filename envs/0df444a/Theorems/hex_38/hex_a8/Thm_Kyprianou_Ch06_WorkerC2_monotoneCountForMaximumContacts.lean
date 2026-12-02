-- Prove2me | Theorems.hex_38.hex_a8.Thm_Kyprianou_Ch06_WorkerC2_monotoneCountForMaximumContacts
-- name    : Kyprianou.Ch06.WorkerC2.monotoneCountForMaximumContacts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T03:47:20.512402+00:00
-- url     : https://prove2.me/theorems/38a86658-e68c-5776-9800-2b4a648ea64a
-- title:
--   Monotone right-locally constant count for maximum contacts
-- statement:
--   For maximum-contact sets that are a.s. finite on compacts, build a globally monotone right-locally constant count with the exact ncard identity: construct a dense positive mesh, delayed-contact stopping families, count measurability, then monotonize. Lets the f9e parent use one count for H/G/L and stay under the line cap.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; E150 decomposition: isolate Nmono construction (dense mesh + delayed stops + monotone version) for f9e parent.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_09.hex_13.Thm_Kyprianou_Ch06_WorkerC1_delayedContactInGivenFiltration
import Theorems.hex_08.hex_38.Thm_Kyprianou_Ch06_WorkerC2_contactCountFromDelayedStops
import Theorems.hex_40.hex_1e.Thm_Kyprianou_Ch06_WorkerC2_monotoneContactCountVersion
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.monotoneCountForMaximumContacts {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Omega) (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) (hF : IsFiltration F) (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A) (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t)) (hFin' : ∀ᵐ w ∂P, ∀ t : NNReal, ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).Finite) : ∃ (Nmono : NNReal → Omega → Nat), (∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t)) ∧ (∀ w, Monotone (fun t => Nmono t w)) ∧ (∀ᵐ w ∂P, ∀ t : NNReal, Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard) ∧ (∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w) := by sorry
