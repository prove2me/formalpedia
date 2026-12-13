-- Prove2me | Theorems.hex_28.hex_2b.Thm_KLP2012_Bridges_switchPolicyPostValue
-- name    : KLP2012.Bridges.switchPolicyPostValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:52:12.433134+00:00
-- url     : https://prove2.me/theorems/282bfefe-7498-5d85-81ef-5a41502f062c
-- title:
--   Post-horizon constant cap dividends equal discounted surviving continuation value
-- statement:
--   Couple the residual cash to the fresh future Lévy path, independent of observed reserve and prefix survival.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.switchPolicyPostValue {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (U : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (hs : 0<s) (hUs : Measurable[𝓕 s] (U s))
    (q δ : ℝ) (hδ : 0≤δ) (hq : 0<q)
    (F : ℝ × (ℝ≥0 → ℝ) → ℝ) (hFm : Measurable F)
    (hFB : ∀ p,0≤F p ∧ F p≤δ/q)
    (v : ℝ → ℝ)
    (hMean : ∀ z≥0,(∫ ξ,F (z,fun u=>X.X u ξ) ∂P)=v z)
    (hTail : ∀ ω u,U (s+u) ω=U s ω+(X.X (s+u) ω-X.X s ω)-δ*(u:ℝ))
    (hF : ∀ z w,(∀ u,ContinuousWithinAt w (Ici u) u) → F (z,w) =
      ∫ t in {t : ℝ|0≤t ∧ ENNReal.ofReal t<
        lower (fun u (_ : Unit)=>z+w u-δ*(u:ℝ)) 0 ()},Real.exp (-q*t)*δ)
    (hA : MeasurableSet[𝓕 s] {ω : Ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω}) :
    let A := {ω : Ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω}
    (∫ ω,∫ t in {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t < lower U 0 ω},Real.exp (-q*t)*δ ∂volume ∂P) =
      Real.exp (-q*(s:ℝ))*(∫ ω in A,v (U s ω) ∂P)  := by sorry
