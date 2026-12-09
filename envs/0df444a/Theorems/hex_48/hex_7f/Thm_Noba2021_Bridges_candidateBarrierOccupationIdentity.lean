-- Prove2me | Theorems.hex_48.hex_7f.Thm_Noba2021_Bridges_candidateBarrierOccupationIdentity
-- name    : Noba2021.Bridges.candidateBarrierOccupationIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:47:36.159964+00:00
-- url     : https://prove2.me/theorems/487f911c-1e37-5430-b068-f2d30c9265c2
-- title:
--   Candidate comparison with an actual wider barrier equals the discounted generator occupation
-- statement:
--   Use the exact finite and perpetual ledgers. At the lower boundary either the origin is regular or the nonnegative BV drift gives pure jump injections.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.candidateBarrierOccupationIdentity {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (q β : ℝ) (hq : 0<q) (hβ : 1<β) (hreg : ExitRegular M q)
    (d e : ℝ → ℝ)
    (a : ℝ) (ha : a=candidate M q β)
    (w : ℝ → ℝ) (hw₀ : w=v M q β a) (hw : Slopes w β)
    (hC : Cline1 w d) (hC' : ¬BV M → Cline2 w d e)
    (hAff : ∀ z≥a,w z=w a+(z-a))
    (hLower : ∀ z≤0,w z=w 0+β*z)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hGen : ∀ t>0,g t=generator M w d e t-q*w t)
    (hGR : ∀ t≥0, ContinuousWithinAt g (Ici t) t)
    (hBound : ∀ B≥0, ∃ C≥0, ∀ t∈Icc (0:ℝ) B, |g t|≤C)
    (b : ℝ) (hb : Eligible M b) (hba : a≤b) :
    ∃ Y : Ω×ℝ → ℝ, Measurable Y ∧
      (∀ᵐ ω ∂P,Y (ω,0)=b ∧ (∀ t≥0,Y (ω,t)∈Icc 0 b) ∧
        ContinuousWithinAt (fun t => Y (ω,t)) (Ici (0:ℝ)) 0) ∧
      v M q β b b-w b =
        ∫ ω, ∫ s in Ici (0:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P := by sorry
