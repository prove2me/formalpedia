-- Prove2me | solution 1 for StableMatchingBounds.integrable_log_candidateCount
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:03:53.312362+00:00
-- url     : https://prove2.me/submissions/377e3e3c-a323-4e9e-a207-9dd7f87c0490

import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_54.hex_fa.Def_StableMatchingBounds_Reveal_Distribution
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds


theorem solution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) :
    Integrable (fun U : RevealPriority smp => Real.log (candidateCount D U m : ℝ))
      (revealPriorityMeasure smp) := by
  classical
  let earlier (U : RevealPriority smp) : Finset smp.Man :=
    Finset.univ.filter fun v => U.RevealedBefore v m
  let score (s : Finset smp.Man) : ℝ :=
    Real.log (({t | ∃ E : LowerSet (Rotation smp), boundaryVector E m = t ∧
      ∀ v ∈ s, boundaryVector E v = boundaryVector D v} : Set ℕ).ncard : ℝ)

  have hFactor (U : RevealPriority smp) : Real.log (candidateCount D U m : ℝ) = score (earlier U) := by
    have hCandidates : candidateBoundaries D U m =
        {t | ∃ E : LowerSet (Rotation smp), boundaryVector E m = t ∧
          ∀ v ∈ earlier U, boundaryVector E v = boundaryVector D v} := by
      ext t
      simp [candidateBoundaries, earlier]
    simp only [candidateCount, score, hCandidates]

  have hMeasurable (s : Finset smp.Man) : MeasurableSet {U | earlier U = s} := by
    have hSet : {U | earlier U = s} =
        ⋂ v : smp.Man, {U : RevealPriority smp | U.RevealedBefore v m ↔ v ∈ s} := by
      ext U
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [Finset.ext_iff]
      simp [earlier]
    rw [hSet]
    apply MeasurableSet.iInter
    intro v
    have hLt : MeasurableSet {U : RevealPriority smp | U.RevealedBefore v m} :=
      measurableSet_lt (measurable_pi_apply v) (measurable_pi_apply m)
    by_cases hv : v ∈ s
    · simpa [hv] using hLt
    · simp only [hv, iff_false]
      exact hLt.compl

  -- 公開済みの男性集合ごとに定数となるので、可測集合の指示関数の有限和で表せる。
  have hExpand : (fun U : RevealPriority smp => Real.log (candidateCount D U m : ℝ)) =
      fun U => ∑ s : Finset smp.Man, {V | earlier V = s}.indicator (fun _ => score s) U := by
    funext U
    rw [hFactor]
    symm
    rw [Finset.sum_eq_single (earlier U)]
    · exact Set.indicator_of_mem (show U ∈ {V | earlier V = earlier U} from rfl) _
    · intro s _ hs
      apply Set.indicator_of_notMem
      exact fun h => hs (Eq.symm h)
    · simp
  rw [hExpand]
  exact integrable_finset_sum Finset.univ fun s _ => (integrable_const (score s)).indicator (hMeasurable s)
