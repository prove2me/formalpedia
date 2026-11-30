-- Prove2me | Theorems.hex_26.hex_d6.Thm_Kyprianou_Ch04_exercise41BoundaryStrictPositiveV21
-- name    : Kyprianou.Ch04.exercise41BoundaryStrictPositiveV21
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T15:03:44.183838+00:00
-- url     : https://prove2.me/theorems/26d63c75-5093-4c92-b1bc-779532f9a009
-- title:
--   exercise41BoundaryStrictPositiveV21
-- statement:
--   One indicator boundary ledger with its finite correction.
-- source:
--   Kyprianou (2006), Exercise 4.1(ii)

import Mathlib
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical Kyprianou.Ch04
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise41BoundaryStrictPositiveV21
    {Ω : Type}
    (X Xleft : NNReal → Ω → ℝ) (w : Ω) (t : NNReal)
    (hzero : X 0 w = 0)
    (hVisits : ∀ t : NNReal, Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧ X s w = 0})
    (hNoJump : ∀ s : NNReal, 0 < s → Xleft s w = 0 → X s w = 0)
    (f : NNReal → ℝ)
    (hf : ∀ s, f s = (if X s w < 0 then -1 else 0))
    (hl : ∀ s, 0 < s → Function.leftLim f s = (if 0 < Xleft s w then 0 else -1))
    (hs : Set.Finite (Function.support (fun u : Ioc (0 : NNReal) t => f u - Function.leftLim f u)))
    (hSum : f t = ∑' u : Ioc (0 : NNReal) t, (f u - Function.leftLim f u)) :
    let a := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0
    let b := fun x : ℝ => if 0 < x then (1 : ℝ) else 0
    let A : ℝ := ∑ s ∈ (hVisits t).toFinset, if Xleft s w = 0 then 1 else 0
    let B : ℝ := (if 0 < t then 1 else 0) +
      ∑ s ∈ (hVisits t).toFinset, if s < t then 1 else 0
    Summable (fun s : Ioc (0 : NNReal) t => ‖b (X s w) - b (Xleft s w)‖) ∧
    b (X t w) = b (X 0 w) + (∑' s : Ioc (0 : NNReal) t, (b (X s w) - b (Xleft s w))) + B := by
  sorry
