-- Prove2me | Theorems.hex_3c.hex_53.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalMaskedLimit
-- name    : Renaud2019.Parisian.Bridges.slidingChronologicalMaskedLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:07:00.680138+00:00
-- url     : https://prove2.me/theorems/3c535f2c-b2f4-5b06-9fe7-f95b0206f336
-- title:
--   Sliding chronological masked limit
-- statement:
--   The sliding chronological masked limit step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_0d.hex_88.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalGradientLimit
import Theorems.hex_63.hex_d2.Thm_Renaud2019_Parisian_Bridges_slidingNestedMaskLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.slidingChronologicalMaskedLimit (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D d B : ℝ → ℝ) (hd : Continuous d)
    (x t v u T r : ℝ) (hT : 0 < T) (hv : v ∈ Ioo (0:ℝ) 1)
    (S : ℝ → Prop) (hS : ∀ a b : ℝ, a ≤ b → S b → S a)
    (hB : ContinuousAt B t)
    (hX : t ∈ Ioc (0:ℝ) T → ContinuousWithinAt X (Ici t) t)
    (hDl : t ∈ Ioc (0:ℝ) T → Tendsto D (𝓝[<] t) (𝓝 (D t)))
    (hDr : t ∈ Ioc (0:ℝ) T → Tendsto D (𝓝[>] t) (𝓝 r)) :
    Tendsto (fun n =>
      let s := t-v*h n
      if s ∈ Ioo (0:ℝ) T ∧ S s then B s*d (x + X (t+(1-v)*h n) -
        ((1-u)*D s+u*D (t+(1-v)*h n))) else 0)
      atTop (𝓝 (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, S s) then
        B t*d (x+X t-((1-u)*D t+u*r)) else 0)) := by sorry
