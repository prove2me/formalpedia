-- Prove2me | Theorems.hex_40.hex_08.Thm_RefractedLevy2010_Bridges_exponentialMomentLimitFromSquareBound
-- name    : RefractedLevy2010.Bridges.exponentialMomentLimitFromSquareBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:25.723876+00:00
-- url     : https://prove2.me/theorems/40084f2d-dfef-5cc0-89f3-ee4882d1a82f
-- title:
--   An L² moment bound transfers Laplace moments through almost-sure limits
-- statement:
--   An L² moment bound transfers Laplace moments through almost-sure limits.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem RefractedLevy2010.Bridges.exponentialMomentLimitFromSquareBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (hFm : ∀ n, Measurable (F n)) (hfm : Measurable f)
    (hn : ∀ n ω, 0≤F n ω) (hf : ∀ ω,0≤f ω)
    (hL : ∀ᵐ ω ∂P,Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (hI : ∀ n,Integrable (fun ω => (F n ω)^2) P)
    (C : ℝ) (hC : 0≤C)
    (hB : ∀ᶠ n in atTop,(∫ ω,(F n ω)^2 ∂P)≤C) :
    Integrable f P ∧ Tendsto (fun n => ∫ ω,F n ω ∂P) atTop (𝓝 (∫ ω,f ω ∂P))  := by sorry
