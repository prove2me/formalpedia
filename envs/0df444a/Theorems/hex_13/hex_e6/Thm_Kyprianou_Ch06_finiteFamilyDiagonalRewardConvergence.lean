-- Prove2me | Theorems.hex_13.hex_e6.Thm_Kyprianou_Ch06_finiteFamilyDiagonalRewardConvergence
-- name    : Kyprianou.Ch06.finiteFamilyDiagonalRewardConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:23:27.791131+00:00
-- url     : https://prove2.me/theorems/13e6ba6b-9b68-4aa5-849e-2c77e51078da
-- title:
--   Common diagonal and almost sure subsequence for finite reward family
-- statement:
--   A finite family of reward approximations whose fixed clipping rows converge almost surely and whose squared errors are uniformly bounded by vanishing clipping levels has a common diagonal and subsequence along which all approximations converge almost surely.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteFamilyDiagonalRewardConvergence {Omega I : Type} [MeasurableSpace Omega] [Fintype I]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f Y : I → ℕ → ℕ → Omega → ℝ) (g : I → Omega → ℝ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hzero : Tendsto a atTop (nhds 0))
    (C : I → ℝ)
    (hY : ∀ i n k, AEStronglyMeasurable (Y i n k) P)
    (hlim : ∀ i n, ∀ᵐ w ∂P, Tendsto (fun k => Y i n k w) atTop (nhds (g i w)))
    (hSq : ∀ i n k, Integrable (fun w => (f i n k w-Y i n k w)^2) P)
    (hVar : ∀ i n k, (∫ w, (f i n k w-Y i n k w)^2 ∂P) ≤ a n*C i) :
    ∃ K ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ w ∂P, ∀ i, Tendsto (fun n => f i (ns n) (K (ns n)) w) atTop (nhds (g i w)) := by
  sorry
end Kyprianou.Ch06
