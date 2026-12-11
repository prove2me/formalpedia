-- Prove2me | solution 1 for StableMatchingBounds.two_thirds_basicSaving_le_averageBasicCredit
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:47:17.57483+00:00
-- url     : https://prove2.me/submissions/f7d01208-6871-43ee-b0c6-4e38e4fc399c

import Mathlib
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_64.hex_0a.Def_StableMatchingBounds_AdditiveSavings_SupportSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_37.hex_19.Def_StableMatchingBounds_BasicSavings_BasicCredit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_17.hex_52.Def_StableMatchingBounds_BasicSavings_PointedMatching
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_d9.hex_d9.Def_StableMatchingBounds_BasicSavings_SimpleFrequency
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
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
import Theorems.hex_7f.hex_23.Thm_StableMatchingBounds_averageBasicCredit_eq_sub_expectedSimpleDirections
import Theorems.hex_1e.hex_1a.Thm_StableMatchingBounds_expectedSimpleDirections_bounds
import Theorems.hex_4b.hex_8a.Thm_StableMatchingBounds_savingDelta_sub_succ

open MeasureTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 深さ1と2の基準節約量の差。 -/
private theorem savingDelta_one_sub_two :
    savingDelta 1 - savingDelta 2 = Real.log 2 / 12 := by
  convert savingDelta_sub_succ 1 (by decide) using 1
  norm_num
  ring

end StableMatchingBounds

open StableMatching StableMatching.SMP

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

end StableMatchingBounds

open StableMatching StableMatching.SMP

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n}


theorem solution
    (smp : SMP n) (hn : 0 < n) :
    (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) ≤
      averageBasicCredit smp := by
  have hDelta : 0 ≤ savingDelta 1 - savingDelta 2 := by
    rw [savingDelta_one_sub_two]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hSimple := (expectedSimpleDirections_bounds smp).2.2
  rw [averageBasicCredit_eq_sub_expectedSimpleDirections smp hn]
  calc
    _ = 2 * savingDelta 1 - (savingDelta 1 - savingDelta 2) * ((4 : ℝ) / 3) := by ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hSimple hDelta) _
