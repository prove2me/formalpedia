-- Prove2me | Theorems.hex_11.hex_65.Thm_KLP2012_Bridges_pathwiseCapFunctional
-- name    : KLP2012.Bridges.pathwiseCapFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:57.646549+00:00
-- url     : https://prove2.me/theorems/11657d94-14fc-5698-9ad1-f4a6f5abbc79
-- title:
--   Jointly measurable monotone constant-rate cash on path space
-- statement:
--   Use rational observations for the strict ruin clock and express the cash as an integral of a jointly measurable kernel. It is bounded by cap divided by discount.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private def rationalPathLower (Y : ℝ≥0 → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ⨅ r : ℚ, if 0 < r ∧ Y (r:ℝ).toNNReal < b then ENNReal.ofReal r else ⊤

theorem KLP2012.Bridges.pathwiseCapFunctional (δ q : ℝ) (hδ : 0≤δ) (hq : 0<q) :
    ∃ F : ℝ × (ℝ≥0 → ℝ) → ℝ, Measurable F ∧
      (∀ p, 0≤F p ∧ F p≤δ/q) ∧ (∀ w,Monotone (fun z=>F (z,w))) ∧
      (∀ z w, (∀ s,ContinuousWithinAt w (Ici s) s) →
        F (z,w) = ∫ t in {t : ℝ | 0≤t ∧ ENNReal.ofReal t <
          lower (fun u (_ : Unit)=>z+w u-δ*(u:ℝ)) 0 ()},Real.exp (-q*t)*δ)  := by sorry
