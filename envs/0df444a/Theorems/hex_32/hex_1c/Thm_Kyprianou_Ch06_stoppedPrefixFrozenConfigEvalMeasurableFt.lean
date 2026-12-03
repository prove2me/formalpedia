-- Prove2me | Theorems.hex_32.hex_1c.Thm_Kyprianou_Ch06_stoppedPrefixFrozenConfigEvalMeasurableFt
-- name    : Kyprianou.Ch06.stoppedPrefixFrozenConfigEvalMeasurableFt
-- status  : Proved
-- author  : @Cloud 
-- created : 2026-12-03T02:54:28.501345+00:00
-- url     : https://prove2.me/theorems/321c83cf-5c9b-5751-8e77-541920a9c344
-- title:
--   Evaluations of the stopped-prefix excursion configuration are measurable at the freezing time
-- statement:
--   Let $X$ be a real L\u00e9vy process with an admissible local time $L$ at its maximum, an independently marked maximum clock, and a complete adapted filtration $F$, and fix a freezing time $t$ and a measurable set $S$ of marked excursion points. Write $\mu_t(w)$ for the preterminal excursion configuration of the stopped-prefix path and stopped-prefix clock at the sample point $w$. Then the evaluation map
--
--   $$
--   w \longmapsto \mu_t(w)(S)
--   $$
--
--   is measurable with respect to the time-$t$ sigma-algebra $F_t$, as an extended nonnegative real valued function.
--
--   This is the evaluation form of the measurability core of the frozen-configuration event in the proof of Theorem 6.15 of Kyprianou (2006), Chapter 6. By the Giry measurability criterion, measurability of all evaluations of a measure-valued map is equivalent to measurability of the map itself, so this lemma is the single remaining step in showing that the frozen configuration is $F_t$-measurable: freezing the path at time $t$ cannot create excursion information that was not already available by time $t$.
--
--   **Formalization Note** The configuration is the counting measure built from the canonical indexed excursions of the stopped-prefix path and the stopped-prefix clock, and measurability is stated for the evaluation at an arbitrary measurable set $S$ of points $(a, z)$ with local-time label $a$ and excursion mark $z$.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Levy Processes, Chapter 6, Theorem 6.15 (excursion point process); evaluation-form helper lemma extracted for the mission decomposition of excursionPointProcessWithPossibleKillingV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.stoppedPrefixFrozenConfigEvalMeasurableFt
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (t : NNReal)
    (S : Set (NNReal × ExcursionMarkV2))
    (hS : MeasurableSet S) :
    @Measurable Omega ENNReal (F t) inferInstance
      (fun w => preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w S) := by sorry
