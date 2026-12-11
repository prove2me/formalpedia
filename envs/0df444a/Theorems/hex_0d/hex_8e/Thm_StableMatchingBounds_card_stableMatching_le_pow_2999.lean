-- Prove2me | Theorems.hex_0d.hex_8e.Thm_StableMatchingBounds_card_stableMatching_le_pow_2999
-- name    : StableMatchingBounds.card_stableMatching_le_pow_2999
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:44:01.310468+00:00
-- url     : https://prove2.me/theorems/0d8edbe8-945c-5846-a3f5-87e2be1af815
-- title:
--   At most $2.999^n$ stable matchings
-- statement:
--   For every $n\ge 0$ and every stable marriage instance with $n$ men and $n$ women and strict, complete preference lists, let $N$ be its number of stable matchings. Then
--
--   $$
--   N\le(2.999)^n.
--   $$
--
--   **Formalization Note.** This zero-inclusive, non-strict version is a formal extension of the strict inequality in Theorems 1.1 and 6.20 of the paper.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/MainTheorem.lean#L22-L32
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Theorem 1.1 = Theorem 6.20 (formal extension), PDF page 44, https://arxiv.org/pdf/2611.06604v1#page=44

import Mathlib
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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
import Mathlib.Order.Minimal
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
import Definitions.hex_d7.hex_c9.Def_StableMatchingBounds_LocalCharging_Assignment
import Definitions.hex_34.hex_df.Def_StableMatchingBounds_LocalCharging_Average
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_c7.hex_a0.Def_StableMatchingBounds_LocalCharging_FourPerson_Image
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
import Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
import Definitions.hex_7a.hex_da.Def_StableMatchingBounds_LocalCharging_Recipients
import Definitions.hex_1e.hex_d2.Def_StableMatchingBounds_Numerics_BasicSavings
import Definitions.hex_a3.hex_29.Def_StableMatchingBounds_Numerics_CreditBudgets
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_98.hex_b1.Def_StableMatchingBounds_Numerics_LocalCharging
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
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

open StableMatching StableMatching.SMP

open StableMatchingBounds

theorem StableMatchingBounds.card_stableMatching_le_pow_2999
    {n : ℕ} (smp : SMP n) :
    (Fintype.card smp.StableMatching : ℝ) ≤ (2.999 : ℝ) ^ n := by sorry
