-- Prove2me | Theorems.hex_03.hex_b4.Thm_Kyprianou_Ch07_frullaniMarginalControlSlopePositivityV1
-- name    : Kyprianou.Ch07.frullaniMarginalControlSlopePositivityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:43:23.285107+00:00
-- url     : https://prove2.me/theorems/03b4e5b5-1b7c-5b0d-92ff-e38eb77e8c2e
-- title:
--   Kyprianou.Ch07.frullaniMarginalControlSlopePositivityV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.frullaniMarginalControlSlopePositivityV1 from oversized parent candidate 8e9972d8cdfb62346392a8ec6533ec92a84227927be2b192710e7da136bff64a.
-- source:
--   candidate-decomposition:9caa8425-fb7b-5b6d-9960-a9ea15457664:8e9972d8cdfb62346392a8ec6533ec92a84227927be2b192710e7da136bff64a

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.frullaniMarginalControlSlopePositivityV1
    (g h : ℝ → ℝ → ℝ) (R d e : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hg : ∀ q : ℝ, 0 < q → IntegrableOn (fun t : ℝ => Real.exp (-t) * g q t / t) (Ioi 0))
    (hh : ∀ q : ℝ, 0 < q → IntegrableOn (fun t : ℝ => Real.exp (-t) * h q t / t) (Ioi 0))
    (hclose : ∀ q t : ℝ, 0 < q → 0 < t → |g q t - h q t| ≤ R*t)
    (hgd : Tendsto (fun q : ℝ => Real.exp (∫ t in Ioi (0:ℝ), Real.exp (-t) * g q t / t) / q) atTop (𝓝 d))
    (hhe : Tendsto (fun q : ℝ => Real.exp (∫ t in Ioi (0:ℝ), Real.exp (-t) * h q t / t) / q) atTop (𝓝 e)) :
    0 < d ↔ 0 < e := by sorry
