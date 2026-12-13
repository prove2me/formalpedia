-- Prove2me | Theorems.hex_34.hex_7e.Thm_RefractedLevy2010_Bridges_occupationDensityIntervalConvergence
-- name    : RefractedLevy2010.Bridges.occupationDensityIntervalConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:47:14.770657+00:00
-- url     : https://prove2.me/theorems/347e06f9-b09b-5726-8bec-193c5cabdb59
-- title:
--   Dominated convergence for occupation masses on a finite interval
-- statement:
--   Insert the genuine density identities and use nonnegative dominated convergence with a finite interval measure.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.occupationDensityIntervalConvergence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (q l u : ℝ) (F : ℝ → ℝ) (Fn : ℕ → ℝ → ℝ)
    (hD : ∀ n, HasDensity P (Un n) q (fun _ => ⊤) (Fn n))
    (hLim : ∀ y, Tendsto (fun n => Fn n y) atTop (𝓝 (F y)))
    (B : ℝ) (hB : ∀ᶠ n in atTop, ∀ y ∈ Icc l u, Fn n y ≤ B) :
    Tendsto (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u))
      atTop (𝓝 (∫⁻ y in Icc l u, ENNReal.ofReal (F y)))  := by sorry
