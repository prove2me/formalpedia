-- Prove2me | Theorems.hex_3f.hex_70.Thm_Kyprianou_Ch07_Bridges_iidNonnegativeInfiniteMeanStrongLaw
-- name    : Kyprianou.Ch07.Bridges.iidNonnegativeInfiniteMeanStrongLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:07:54.79213+00:00
-- url     : https://prove2.me/theorems/3f706c31-fa9c-45b3-aad3-581316905343
-- title:
--   Infinite mean strong law for nonnegative IID marks
-- statement:
--   Truncate nonnegative IID marks at each integer level and apply the proved ordinary strong law simultaneously for all levels. Monotone convergence makes the truncated expectations unbounded. Each original average dominates every truncated average, so the original averages tend to positive infinity almost surely.
-- source:
--   Erickson (1973), Lemma 4; bounded-truncation strong law.

import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.iidNonnegativeInfiniteMeanStrongLaw {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (hm : ∀ n, Measurable (Z n))
    (hi : iIndepFun Z P) (hId : ∀ n, P.map (Z n)=P.map (Z 0))
    (hNon : ∀ n w, 0≤Z n w)
    (hInf : (∫⁻ w,ENNReal.ofReal (Z 0 w) ∂P)=⊤) :
    ∀ᵐ w ∂P,Tendsto (fun n : Nat => (n:Real)⁻¹ * ∑ i ∈ Finset.range n,Z i w) atTop atTop := by
  sorry
