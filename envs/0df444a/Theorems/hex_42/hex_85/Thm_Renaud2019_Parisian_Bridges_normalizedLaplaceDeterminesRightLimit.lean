-- Prove2me | Theorems.hex_42.hex_85.Thm_Renaud2019_Parisian_Bridges_normalizedLaplaceDeterminesRightLimit
-- name    : Renaud2019.Parisian.Bridges.normalizedLaplaceDeterminesRightLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:46:44.385864+00:00
-- url     : https://prove2.me/theorems/428549dc-b3c2-576a-9a77-000de4f7ab45
-- title:
--   Normalized Laplace limits identify extended right limits
-- statement:
--   Bound the function on an interval next to zero using the assumed extended-real limit, and show that the weighted integral over each fixed complement decays. Compare with the explicit normalized exponential integral.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.normalizedLaplaceDeterminesRightLimit {ι : Type*} (l : Filter ι) [l.NeBot] (tSeq : ι → ℝ)
    (htSeq : Tendsto tSeq l atTop) (f : ℝ → ℝ) (s k : ℝ) (r : EReal) (hs : 0 < s)
    (hf : Measurable f) (hn : ∀ x > 0, 0 ≤ f x)
    (hI : IntegrableOn (fun x : ℝ => Real.exp (-s*x)*f x) (Ioi 0))
    (hR : Tendsto (fun x => (f x : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 r))
    (hK : Tendsto (fun i => tSeq i*(∫ x in Ioi (0 : ℝ), Real.exp (-tSeq i*x)*f x))
      l (𝓝 k)) :
    r = (k : EReal) := by sorry
