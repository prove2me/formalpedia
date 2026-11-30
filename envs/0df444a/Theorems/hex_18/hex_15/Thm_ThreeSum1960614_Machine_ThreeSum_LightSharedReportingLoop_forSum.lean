-- Prove2me | Theorems.hex_18.hex_15.Thm_ThreeSum1960614_Machine_ThreeSum_LightSharedReportingLoop_forSum
-- name    : ThreeSum1960614.Machine.ThreeSum.LightSharedReportingLoop.forSum
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-10-15T06:49:27.164983+00:00
-- url     : https://prove2.me/theorems/1815d742-df40-47df-b83f-a4ea9d9f4dbd
-- title:
--   A counted-loop rule with summed round budgets
-- statement:
--   Let $\lambda,P,d$ be limits, program and depth, $\sigma$ an initial state, $i$ a counter variable, $u$ a loop-bound expression, $s$ a body, $Q$ a final-state predicate, $I_j$ invariants and $b_j$ natural round budgets. Fix $n,T\in\mathbb N$. Assume initializing counter $i$ to zero establishes $I_0$; round $j<n$ starting with counter $j$ and $I_j$ ends within $b_j$, preserves that counter, and establishes $I_{j+1}$ after increment; the final invariant/counter imply $Q$; and throughout $j\le n$, $u$ is safe and evaluates to $n$. If $n$ fits a word and
--
--   $$\sum_{j<n}(\operatorname{cost}(u)+b_j+7)+\operatorname{cost}(u)+5\le T,$$
--
--   then the actual counted loop ends within $T$ and satisfies $Q$.
--
--   This charges variable-cost reporting rounds by their exact finite sum, including loop overhead.
-- source:
--   https://github.com/Anchen0823/three-sum-1960614/blob/8c25c0325de5be4286413f39ca0c9278aad33f52/Submission/ThreeSum/LightSharedReportingLoop.lean#L9-L65

import Aesop
import Definitions.hex_a1.hex_6e.Def_APSPSource_RemainingDefinitions
import Definitions.hex_63.hex_d0.Def_APSPSource_ThreeSumApsp_Lang_Regions
import Definitions.hex_c7.hex_e5.Def_APSPSource_ThreeSumApsp_Lang_Syntax
import Definitions.hex_2e.hex_af.Def_APSPSource_ThreeSumApsp_Util_Index
import Definitions.hex_a3.hex_9a.Def_APSPSource_ThreeSumApsp_Util_List
import Definitions.hex_10.hex_a5.Def_ThreeSum1960614_Machine_Bundle003
import Definitions.hex_85.hex_43.Def_ThreeSum1960614_Machine_Bundle004
import Definitions.hex_e7.hex_15.Def_ThreeSum1960614_Machine_Bundle005
import Definitions.hex_47.hex_e7.Def_ThreeSum1960614_Machine_Bundle006
import Definitions.hex_44.hex_54.Def_ThreeSum1960614_Machine_Bundle007
import Definitions.hex_e4.hex_ee.Def_ThreeSum1960614_Machine_Bundle008
import Definitions.hex_f5.hex_92.Def_ThreeSum1960614_Machine_Bundle009
import Definitions.hex_67.hex_0a.Def_ThreeSum1960614_Machine_Bundle010
import Definitions.hex_cc.hex_8f.Def_ThreeSum1960614_Machine_Bundle011
import Definitions.hex_ca.hex_bd.Def_ThreeSum1960614_Machine_Bundle012
import Definitions.hex_9b.hex_c2.Def_ThreeSum1960614_Machine_Bundle013
import Definitions.hex_1c.hex_55.Def_ThreeSum1960614_Machine_Bundle014
import Definitions.hex_8c.hex_86.Def_ThreeSum1960614_Machine_Bundle015
import Definitions.hex_b2.hex_92.Def_ThreeSum1960614_Machine_Bundle017
import Definitions.hex_12.hex_04.Def_ThreeSum1960614_Machine_Bundle018
import Definitions.hex_e6.hex_f9.Def_ThreeSum1960614_Machine_Bundle019
import Definitions.hex_1c.hex_fe.Def_ThreeSum1960614_Machine_Bundle020
import Definitions.hex_8d.hex_fe.Def_ThreeSum1960614_Machine_Bundle021
import Definitions.hex_56.hex_08.Def_ThreeSum1960614_Machine_Bundle022
import Definitions.hex_d5.hex_f7.Def_ThreeSum1960614_Machine_Bundle023
import Definitions.hex_10.hex_86.Def_ThreeSum1960614_Machine_Bundle024
import Definitions.hex_36.hex_7d.Def_ThreeSum1960614_Machine_Bundle025
import Definitions.hex_05.hex_96.Def_ThreeSum1960614_Machine_Bundle026
import Definitions.hex_e2.hex_1f.Def_ThreeSum1960614_Machine_Bundle027
import Definitions.hex_c7.hex_23.Def_ThreeSum1960614_Machine_Bundle028
import Definitions.hex_27.hex_36.Def_ThreeSum1960614_Machine_Bundle029
import Definitions.hex_0d.hex_a7.Def_ThreeSum1960614_Machine_Bundle030
import Definitions.hex_38.hex_c0.Def_ThreeSum1960614_Machine_Bundle031
import Definitions.hex_ec.hex_88.Def_ThreeSum1960614_Machine_Bundle032
import Definitions.hex_16.hex_5a.Def_ThreeSum1960614_Machine_Bundle033
import Definitions.hex_d9.hex_a2.Def_ThreeSum1962Source_Bundle01
import Definitions.hex_ed.hex_6c.Def_ThreeSum1962Source_Bundle02
import Definitions.hex_53.hex_44.Def_ThreeSum1962Source_Bundle03
import Definitions.hex_e4.hex_ca.Def_ThreeSum1962Source_Bundle04
import Definitions.hex_b5.hex_df.Def_ThreeSum1962Source_Bundle05
import Definitions.hex_6d.hex_5e.Def_ThreeSum1962Source_Bundle06
import Definitions.hex_17.hex_ac.Def_ThreeSum1962Source_Bundle07
import Definitions.hex_a4.hex_fb.Def_ThreeSum1962Source_Bundle08
import Definitions.hex_f0.hex_32.Def_ThreeSum1962Source_Bundle09
import Definitions.hex_2d.hex_62.Def_ThreeSum1962Source_Bundle10
import Definitions.hex_4d.hex_80.Def_ThreeSum1962Source_Bundle11
import Definitions.hex_d5.hex_84.Def_ThreeSum1962Source_Bundle12
import Definitions.hex_0d.hex_97.Def_ThreeSum1962Source_Bundle13
import Definitions.hex_f8.hex_5c.Def_ThreeSum1962Source_Bundle14
import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Notation
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pi
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_77.hex_af.Thm_ThreeSum1960614_Machine_Light_Ends_while

namespace Light
end Light
namespace ThreeSum
end ThreeSum
namespace ThreeSum.LightSharedReportingLoop
end ThreeSum.LightSharedReportingLoop
namespace ThreeSum1960614.Machine.Light
end ThreeSum1960614.Machine.Light
namespace ThreeSum1960614.Machine.ThreeSum
end ThreeSum1960614.Machine.ThreeSum
namespace ThreeSum1960614.Machine.ThreeSum.LightSharedReportingLoop
end ThreeSum1960614.Machine.ThreeSum.LightSharedReportingLoop

open _root_.ThreeSum
open _root_.ThreeSum1960614.Machine.ThreeSum

open _root_.ThreeSum1960614.Machine.ThreeSum.LightSharedReportingLoop

open _root_.Light
open _root_.ThreeSum1960614.Machine.Light

theorem ThreeSum1960614.Machine.ThreeSum.LightSharedReportingLoop.forSum {lim : _root_.ThreeSum1960614.Machine.Light.Limits} {P : _root_.ThreeSum1960614.Machine.Light.Program} {d : ℕ}
    {σ : _root_.ThreeSum1960614.Machine.Light.State} {i : ℕ} {hi : _root_.ThreeSum1960614.Machine.Light.Expr} {body : _root_.ThreeSum1960614.Machine.Light.Stmt} {T : ℕ} {Q : _root_.ThreeSum1960614.Machine.Light.State → Prop}
    (I : ℕ → _root_.ThreeSum1960614.Machine.Light.State → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 {σ with loc := Function.update σ.loc i 0})
    (round : ∀ (j : ℕ) (σ : _root_.ThreeSum1960614.Machine.Light.State), j < n → σ.loc i=(j : ℤ) → I j σ →
      _root_.ThreeSum1960614.Machine.Light.Ends lim P d body σ (b j) (fun σ' =>
        σ'.loc i=(j : ℤ) ∧ I (j+1) {σ' with loc := Function.update σ'.loc i ((j : ℤ)+1)}))
    (done : ∀ (σ : _root_.ThreeSum1960614.Machine.Light.State), σ.loc i=(n : ℤ) → I n σ → Q σ)
    (bound : ∀ (j : ℕ) (σ : _root_.ThreeSum1960614.Machine.Light.State), j ≤ n → σ.loc i=(j : ℤ) → I j σ →
      hi.Safe lim σ ∧ hi.val σ=(n : ℤ))
    (hn : (n : ℤ) ≤ lim.word)
    (hT : (∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+5 ≤ T) :
    _root_.ThreeSum1960614.Machine.Light.Ends lim P d (_root_.ThreeSum1960614.Machine.Light.Stmt.for i hi body) σ T Q := by sorry
