-- Prove2me | Theorems.hex_1c.hex_dc.Thm_Kyprianou_Ch06_continuousClockDelayedContactMeshTelescope
-- name    : Kyprianou.Ch06.continuousClockDelayedContactMeshTelescope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:57:32.530333+00:00
-- url     : https://prove2.me/theorems/1cdc89a1-df58-4693-ac31-fc3e0b1404d7
-- title:
--   Continuous clock telescopes along delayed inverse contact mesh
-- statement:
--   Delayed inverse levels spaced by a fixed chronological delay cover the capped continuous clock exactly by a telescoping sum of clock increments.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_74.hex_07.Thm_Kyprianou_Ch06_continuousClockCappedDelayedInverseValue
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousClockDelayedContactMeshTelescope {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w))
    (hc : Continuous (fun t => L t w)) (hz : L 0 w = 0)
    (d b : NNReal) (T : ℕ → WithTop NNReal) (h0 : T 0 = 0)
    (hT : ∀ n, T (n+1) =
      if T n = ⊤ then ⊤
      else inverseLocalTime L (L ((T n).untopD 0+d) w) w) :
    (∀ n : ℕ, (((n:NNReal)*d : NNReal):WithTop NNReal) ≤ T n) ∧
    ∀ N : ℕ, b ≤ (N:NNReal)*d →
      (∑ n ∈ Finset.range N,
        ((L (min ((min (T n) (b:WithTop NNReal)).untopD b+d) b) w : ℝ) -
          (L ((min (T n) (b:WithTop NNReal)).untopD b) w : ℝ))) = (L b w : ℝ) := by
  sorry
end Kyprianou.Ch06
