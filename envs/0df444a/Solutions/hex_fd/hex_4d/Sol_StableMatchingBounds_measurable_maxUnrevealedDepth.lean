-- Prove2me | solution 1 for StableMatchingBounds.measurable_maxUnrevealedDepth
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:10:17.779679+00:00
-- url     : https://prove2.me/submissions/53f0c8d1-febe-4296-b758-b3abefd6f73d

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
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
import Theorems.hex_5e.hex_2e.Thm_StableMatchingBounds_Cone_isUnrevealedAtDepth_iff_le_maxUnrevealedDepth

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

namespace StableMatchingBounds

/-- 最大未公開深度の裾は、優先度の可測な事象をなす。 -/
private theorem measurableSet_maxUnrevealedDepth_ge
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (m : smp.Man) (k : ℕ) :
    MeasurableSet {U | k ≤ Cone.maxUnrevealedDepth D dir U m} := by
  cases hS : Cone.kthSupport D dir m k with
  | none =>
    have hEmpty : {U | k ≤ Cone.maxUnrevealedDepth D dir U m} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U hU
      obtain ⟨S, h, _⟩ := (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir U m k).mpr hU
      rw [hS] at h
      cases h
    rw [hEmpty]
    exact MeasurableSet.empty
  | some S =>
    have hEvent : {U | k ≤ Cone.maxUnrevealedDepth D dir U m} =
        ⋂ v : (S \ {m} : Set smp.Man), {U : RevealPriority smp | U m < U v.val} := by
      ext U
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [← Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth]
      constructor
      · rintro ⟨T, hT, hLater⟩ v
        rw [hS] at hT
        cases hT
        exact hLater v.val v.property
      · intro h
        exact ⟨S, hS, fun v hv => h ⟨v, hv⟩⟩
    rw [hEvent]
    exact MeasurableSet.iInter (fun v =>
      measurableSet_lt (measurable_pi_apply m) (measurable_pi_apply v.val))

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (m : smp.Man) : Measurable (fun U => Cone.maxUnrevealedDepth D dir U m) := by
  apply measurable_to_countable
  intro U
  let k := Cone.maxUnrevealedDepth D dir U m
  have hFiber :
      (fun V => Cone.maxUnrevealedDepth D dir V m) ⁻¹' ({k} : Set ℕ) =
        {V | k ≤ Cone.maxUnrevealedDepth D dir V m} \
          {V | k + 1 ≤ Cone.maxUnrevealedDepth D dir V m} := by
    ext V
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_diff, Set.mem_setOf_eq]
    omega
  change MeasurableSet ((fun V => Cone.maxUnrevealedDepth D dir V m) ⁻¹' ({k} : Set ℕ))
  rw [hFiber]
  exact (measurableSet_maxUnrevealedDepth_ge D dir m k).diff
    (measurableSet_maxUnrevealedDepth_ge D dir m (k + 1))
