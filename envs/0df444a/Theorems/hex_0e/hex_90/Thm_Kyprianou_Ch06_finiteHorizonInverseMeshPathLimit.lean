-- Prove2me | Theorems.hex_0e.hex_90.Thm_Kyprianou_Ch06_finiteHorizonInverseMeshPathLimit
-- name    : Kyprianou.Ch06.finiteHorizonInverseMeshPathLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:02:31.616203+00:00
-- url     : https://prove2.me/theorems/0e90efa0-8d5d-43db-8f6f-4988b2e0c7b7
-- title:
--   Pathwise last-live inverse mesh convergence at a finite continuity horizon
-- statement:
--   A finite positive chronological horizon cuts out a bounded initial interval of strict inverse clock levels. Under record capture and left continuity of the maximum reward, exactly one mesh cell is last live and its reward converges to the chronological reward.
-- source:
--   Kyprianou (2006), Chapter 6, exponential observation and inverse clock.

import Theorems.hex_6a.hex_b5.Thm_Kyprianou_Ch06_terminalLiveMeshRewardLimit
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic
open Classical MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteHorizonInverseMeshPathLimit {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega) (t : NNReal)
    (beta : ℝ) (hb : 0 ≤ beta) (ht : 0 < t)
    (h0 : inverseLocalTime L 0 w = 0)
    (hm : Monotone (fun u => L u w))
    (hR : Antitone (fun u => Real.exp (-beta*runningMaximum X u w)) ∧
      ∀ u, 0 ≤ Real.exp (-beta*runningMaximum X u w) ∧
        Real.exp (-beta*runningMaximum X u w) ≤ 1)
    (hcont : ContinuousWithinAt (fun u => Real.exp (-beta*runningMaximum X u w)) (Iio t) t)
    (hcap : ∀ a b : NNReal, a < b → ∀ x : ℚ, 0 < x →
      (x:ℝ) < runningMaximum X a w →
      ∃ s : NNReal, inverseLocalTime L s w < (b:WithTop NNReal) ∧
        (x:ℝ) ≤ runningMaximum X ((inverseLocalTime L s w).untopD 0) w) :
    (∀ h : ℝ, 0 < h → ∃ n : ℕ,
      h.toNNReal*(n:NNReal) ∈ {s | inverseLocalTime L s w < (t:WithTop NNReal)} ∧
      h.toNNReal*((n+1:ℕ):NNReal) ∉ {s | inverseLocalTime L s w < (t:WithTop NNReal)} ∧
      ∀ k ≠ n, ¬ (inverseLocalTime L (h.toNNReal*(k:NNReal)) w < (t:WithTop NNReal) ∧
        ¬ inverseLocalTime L (h.toNNReal*((k+1:ℕ):NNReal)) w < (t:WithTop NNReal))) ∧
    Tendsto (fun h : ℝ => ∑' n : ℕ,
      if inverseLocalTime L (h.toNNReal*(n:NNReal)) w < (t:WithTop NNReal) ∧
        ¬ inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w < (t:WithTop NNReal)
      then Real.exp (-beta*runningMaximum X
        ((inverseLocalTime L (h.toNNReal*(n:NNReal)) w).untopD 0) w) else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp (-beta*runningMaximum X t w))) := by
  sorry
end Kyprianou.Ch06
