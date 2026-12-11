-- Prove2me | solution 1 for StableMatchingBounds.log_card_stableMatching_le_sum_expected_log_candidateCount
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:09:21.45112+00:00
-- url     : https://prove2.me/submissions/039c8480-926f-408e-9151-6d9f59657f5b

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
import Theorems.hex_73.hex_99.Thm_StableMatchingBounds_ae_injective_revealPriority
import Theorems.hex_c4.hex_2c.Thm_StableMatchingBounds_integrable_log_candidateCount
import Theorems.hex_05.hex_ec.Thm_StableMatchingBounds_log_card_stableMatching_le_sum_average_log_candidateCount

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

/-- 下方閉集合で平均した候補数の対数も優先度に関して可積分である。 -/
private theorem integrable_average_log_candidateCount {n : ℕ} {smp : SMP n} (m : smp.Man) :
    Integrable (fun U : RevealPriority smp =>
      averageOverDownsets (fun D => Real.log (candidateCount D U m : ℝ)))
      (revealPriorityMeasure smp) := by
  unfold averageOverDownsets
  exact (integrable_finset_sum Finset.univ (fun D _ => integrable_log_candidateCount D m)).div_const _

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds


theorem solution
    {n : ℕ} (smp : SMP n) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      ∑ m : smp.Man, (revealPriorityMeasure smp)[fun U : RevealPriority smp =>
        𝔼 D, Real.log (candidateCount D U m : ℝ)] := by
  let contribution (m : smp.Man) (U : RevealPriority smp) : ℝ :=
    averageOverDownsets (fun D => Real.log (candidateCount D U m : ℝ))
  have hIntegrable (m : smp.Man) : Integrable (contribution m) (revealPriorityMeasure smp) :=
    integrable_average_log_candidateCount m
  have hBound : ∀ᵐ U : RevealPriority smp ∂(revealPriorityMeasure smp),
      Real.log (Fintype.card smp.StableMatching : ℝ) ≤ ∑ m : smp.Man, contribution m U := by
    filter_upwards [ae_injective_revealPriority smp] with U hU
    exact log_card_stableMatching_le_sum_average_log_candidateCount U hU
  calc
    Real.log (Fintype.card smp.StableMatching : ℝ) =
        ∫ _ : RevealPriority smp, Real.log (Fintype.card smp.StableMatching : ℝ)
          ∂(revealPriorityMeasure smp) := by simp [Measure.real_def]
    _ ≤ ∫ U : RevealPriority smp, (∑ m : smp.Man, contribution m U)
          ∂(revealPriorityMeasure smp) :=
      integral_mono_ae (integrable_const _)
        (integrable_finset_sum Finset.univ fun m _ => hIntegrable m) hBound
    _ = ∑ m : smp.Man, ∫ U : RevealPriority smp, contribution m U
          ∂(revealPriorityMeasure smp) :=
      integral_finset_sum Finset.univ fun m _ => hIntegrable m
    _ = ∑ m : smp.Man, (revealPriorityMeasure smp)[fun U : RevealPriority smp =>
          𝔼 D, Real.log (candidateCount D U m : ℝ)] := by
      simp only [contribution, averageOverDownsets, Fintype.expect_eq_sum_div_card]
