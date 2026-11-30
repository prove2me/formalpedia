-- Prove2me | Theorems.hex_23.hex_69.Thm_CountingMatroid_Analysis_RestartPhaseWork_restartPhase_otherSteps_le
-- name    : CountingMatroid.Analysis.RestartPhaseWork.restartPhase_otherSteps_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-24T16:05:14.407017+00:00
-- url     : https://prove2.me/theorems/23696b9b-3dc1-4e0c-898c-6bdf67cc79c7
-- title:
--   Explicit nonoracle work bound for a restart phase
-- statement:
--   Let $n,r\in\mathbb N$, let $o_1,o_2$ be Boolean query functions on subsets of $[n]$, and let $s$ be an annealing schedule. A paired state is a subset of $[n]\times\{0,1\}$; a restart cursor stores such a state, a tape position, and an attempt count. Fix a Boolean tape, stored rational multiplier tables $W(a,i)$ indexed by natural-number phases $a$ and ordered distinct empty/full pair indices $i$, and $j,c,K\in\mathbb N$, where $j$ is the stage count and $c$ the initial tape position. For $m\in\mathbb N$, put $\ell_N(m)=\lfloor\log_2m\rfloor+1$, with $\log_2 0=0$. For a reduced rational $x$ with positive denominator, put $\ell_Q(x)=2+\ell_N(|\operatorname{num}(x)|)+\ell_N(\operatorname{den}(x))$. Assume $$\ell_Q(1)+n\bigl(\ell_Q(1)+j\ell_Q(s.\rho)\bigr)\le K,\qquad \ell_Q(W(a,i))\le K\quad\text{for every phase }a\text{ and defect index }i.$$ Let $L=s.L$, $\tau=s.\tau$, $A=s.\mathrm{restartCap}$, $T=s.\mathrm{drawTrials}$, and define the chain-step budget by $$\begin{aligned}C(n,T,K)={}&2+3(3+T(3(4K+n+1)+2))\\&+4n(2n+3)+2(2n+1)+2(n(4n+3)+1)\\&+2(8(n+1)^3+(n+4)K^2+n^2+2)+16K^2+12K+5.\end{aligned}$$ Write $\mathcal W$ for the nonoracle charge, comprising fair-bit reads and named nonoracle instruction tallies. Then $$\begin{aligned}\mathcal W(\operatorname{restartPhase})\le{}&n(2n+3)+j\bigl[1+j(\ell_Q(1)+j\ell_Q(s.\rho))^2\\&+(Ln^2+1)+\tau A(C(n,T,K)+n(4n+3)+3)\bigr].\end{aligned}$$
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/RestartPhaseWork.lean#L57-L117

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_e9.hex_97.Def_CountingMatroid_Analysis_EstimateMedianResource
import Definitions.hex_17.hex_53.Def_CountingMatroid_Analysis_PhaseChainWork
import Definitions.hex_b9.hex_5e.Def_CountingMatroid_Analysis_PhaseResourcePrimitives
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

namespace CountingMatroid.Analysis.RestartPhaseWork
end CountingMatroid.Analysis.RestartPhaseWork
namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
namespace CountingMatroid.Analysis.LeastHalvingsCost
end CountingMatroid.Analysis.LeastHalvingsCost
namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
set_option autoImplicit false
namespace CountingMatroid.Analysis.RestartPhaseWork
end CountingMatroid.Analysis.RestartPhaseWork
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.RestartPhaseWork
open CountingMatroid.Model CountingMatroid.Model.Operations
open CountingMatroid.Model.Subroutines CountingMatroid.Program
open CountingMatroid.Analysis.ResourceBound
open CountingMatroid.Analysis.PhaseChainWork
open CountingMatroid.Analysis.BoundedRunResourceEnvelope
open CountingMatroid.Analysis.ScheduleOtherStepsEnvelope

theorem CountingMatroid.Analysis.RestartPhaseWork.restartPhase_otherSteps_le {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (tape : ℕ → Bool) (s : AnnealingSchedule) (tables : LearnedWeights n)
    (j cursor K : ℕ)
    (hq : binaryRatLength 1 + n * (binaryRatLength 1 + j * binaryRatLength s.ρ) ≤ K)
    (hw : ∀ phase i, binaryRatLength (tables phase i) ≤ K) :
    otherSteps (restartPhase r o₁ o₂ tape s tables j cursor) ≤
      n * (2 * n + 3) + j *
        (1 + j * (binaryRatLength 1 + j * binaryRatLength s.ρ) ^ 2 +
          (s.L * n * n + 1) +
          s.τ * (s.restartCap *
            (chainBudget n s.drawTrials K + n * (4 * n + 3) + 3))) := by sorry
