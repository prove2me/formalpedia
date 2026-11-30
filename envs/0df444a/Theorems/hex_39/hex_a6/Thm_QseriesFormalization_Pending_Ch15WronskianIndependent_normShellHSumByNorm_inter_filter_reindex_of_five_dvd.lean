-- Prove2me | Theorems.hex_39.hex_a6.Thm_QseriesFormalization_Pending_Ch15WronskianIndependent_normShellHSumByNorm_inter_filter_reindex_of_five_dvd
-- name    : QseriesFormalization.Pending.Ch15WronskianIndependent.normShellHSumByNorm_inter_filter_reindex_of_five_dvd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-23T11:16:30.55007+00:00
-- url     : https://prove2.me/theorems/39a610d0-795d-4a74-a22c-ce9e786d53ff
-- title:
--   For $5\mid M$, the sum of $h$ over elements divisible by both $\pi,\bar\pi$ is $25\cdot\sum_{\mathrm{Sh}(M/5)}h$
-- statement:
--   For $M\in\mathbb{N}$ with $M\equiv0\pmod 5$, with $\mathrm{Sh}(n)$ the Gaussian integers of norm $n$ in the box $[-n,n]^2$ and $h(a,b)=\epsilon(a)(a^2-b^2)$, $$\sum_{w\in\mathrm{Sh}(5M):\ \pi\mid w\ \wedge\ \bar\pi\mid w}h(w)=25\sum_{z\in\mathrm{Sh}(M/5)}h(z).$$ Chapter 15.
-- source:
--   Lean formalization (Xiang Huang) of Hei-Chi Chan, An Invitation to q-Series: From Jacobi's Triple Product Identity to Ramanujan's "Most Beautiful Identity" (World Scientific, 2011), Chapter 15. Lean source: https://github.com/xiangyazi24/invitation-to-qseries-lean/blob/5df34b280b6a9c4a68ab09105b4e5d3c7bbe88d1/QseriesFormalization/Pending/Chapter15_WronskianIndependent.lean#L4463-L4553

import Definitions.hex_8c.hex_85.Def_QseriesFormalization_Pending_Chapter15_WronskianIndependent
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery

namespace QseriesFormalization.Pending.Ch13RRCF end QseriesFormalization.Pending.Ch13RRCF
namespace QseriesFormalization.Pending.Ch16MBIProof end QseriesFormalization.Pending.Ch16MBIProof
namespace QseriesFormalization.Pending.JacobiCubeAnalyticToFormal end QseriesFormalization.Pending.JacobiCubeAnalyticToFormal

/-!
# Chapter 15 — independent Wronskian coefficient reduction

This file deliberately avoids importing `Chapter15_R_ODE` and any theorem
depending on `chan_theorem_11_7`.  The remaining open mathematical point is the
all-degree finite double-sum identity between the pentagonal Wronskian
coefficients and the Jacobi-cube Cauchy-square coefficients.
-/

open QseriesFormalization
open QseriesFormalization.Pending
open QseriesFormalization.Pending.Ch15WronskianIndependent

open Filter
open PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open QseriesFormalization.PartIV.Ch19
open QseriesFormalization.Pending.Ch15FormalDeriv
open QseriesFormalization.Pending.Ch16MBIProof
open QseriesFormalization.Pending.Ch13RRCF
open QseriesFormalization.Pending.Ch10TenthOrder
open QseriesFormalization.Pending.JacobiCubeAnalyticToFormal
open QseriesFormalization.Pending.JTPFormalPSPentagonal

/-! ## Quintuple-product logarithmic-derivative route scaffolding -/

/-! ### Executable coefficient model for the cleared logarithmic target -/

/-! ### Direct coefficient model for the eta-quotient side -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-! ### Prime-power local Eisenstein structure -/

/-! ### Theta-log recurrence form of the eta-quotient gap -/

/-! ## Gaussian-integer scaffolding for the 5-string proof -/

/-! ## Explicit coefficient reindexing maps -/

/-! ## Coefficientwise Wronskian reduction to Jacobi cube -/

/-! ### Wide norm shells for 5-recurrence bookkeeping -/

theorem QseriesFormalization.Pending.Ch15WronskianIndependent.normShellHSumByNorm_inter_filter_reindex_of_five_dvd
    (M : ℕ) (hM : M % 5 = 0) :
    (∑ z ∈ (normShellByNorm (5 * M)).filter
        (fun z => piDividesExact z ∧ piBarDividesExact z),
        ((gaussH z : ℤ) : ℚ)) =
      25 * normShellHSumByNorm (M / 5) := by sorry
