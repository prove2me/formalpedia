-- Prove2me | Theorems.hex_1a.hex_3b.Thm_Kyprianou_Ch06_Bridges_regularClockPriorSectionAERepresentableV3
-- name    : Kyprianou.Ch06.Bridges.regularClockPriorSectionAERepresentableV3
-- status  : Proved
-- author  : @Jonats Zerep
-- created : 2026-12-03T02:16:06.308773+00:00
-- url     : https://prove2.me/theorems/1a3bf346-8057-50d4-82a2-a3dd3432d4cd
-- title:
--   Regular clock: prior configuration sections have Ft-measurable AE representatives
-- statement:
--   Let $X$ be a real L\u00e9vy process with an admissible local time $L$ at its maximum, on a filtered probability space satisfying the completeness and adaptedness hypotheses of the parent statement, and assume the regular case, in which $L$ is almost surely continuous with $L_0=0$. For a local-time level $s$, a measurable set $A$ of counting measures on excursion marks, and a deterministic time $t$, consider the section event that the preterminal excursion configuration restricted to marks with label at most $s$ lies in $A$, intersected with the event that the inverse local-time clock at level $s$ does not exceed $t$.
--
--   This lemma asserts that each such section event admits an $\mathcal F_t$-measurable almost-everywhere representative:
--
--   $$\forall t,\quad \exists B \in \mathcal F_t,\qquad P\big( (E_{s,A} \cap \{\tau_s \le t\}) \mathbin{\triangle} B \big) = 0,$$
--
--   where $\tau_s$ is the inverse local-time clock at level $s$ and $\triangle$ denotes symmetric difference.
--
--   Combined with the completeness hypothesis \u2014 every $P$-null set belongs to every $\mathcal F_t$ \u2014 this is exactly the substantive input needed to conclude that the section itself is $\mathcal F_t$-measurable: the section differs from $B$ by subsets of a null set, which completeness absorbs. The stopped-prefix machinery available elsewhere on the platform supplies such representatives only under an independently-marked-clock hypothesis, which is the irregular alternative and is not available in the regular case considered here; isolating the regular-case representability as a single statement is the purpose of this lemma.
--
--   **Formalization Note** The statement uses the canonical excursion configuration `preterminalExcursionConfigurationV2` and the inverse clock `excursionInverseClockV2` from Chapter 6 of Kyprianou (2006).
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Levy Processes with Applications, Chapter 6, Sections 6.2-6.3 (local time at the maximum and excursion point process), printed pp. 139-178.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.regularClockPriorSectionAERepresentableV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i})
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (s : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    ∀ t : NNReal, ∃ B : Set Omega, MeasurableSet[F t] B ∧
      P (({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ B ∪ (B \ ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}))) = 0 := by sorry
