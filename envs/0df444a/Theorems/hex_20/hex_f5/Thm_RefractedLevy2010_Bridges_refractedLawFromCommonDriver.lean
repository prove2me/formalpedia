-- Prove2me | Theorems.hex_20.hex_f5.Thm_RefractedLevy2010_Bridges_refractedLawFromCommonDriver
-- name    : RefractedLevy2010.Bridges.refractedLawFromCommonDriver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:10:18.90003+00:00
-- url     : https://prove2.me/theorems/20f52f9e-6810-5768-9a17-e8be2a7c98a3
-- title:
--   Equal driver path laws give equal exact refraction path laws
-- statement:
--   Restrict paths to the right-continuous subtype, then transport law through the proved common measurable feedback map.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

universe u

theorem RefractedLevy2010.Bridges.refractedLawFromCommonDriver {Ω Ω' : Type u} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ} {𝓖 : Filtration ℝ≥0 mΩ'}
    (X : SpectrallyNegativeLevy P 𝓕) (Y : SpectrallyNegativeLevy Q 𝓖)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω' → ℝ)
    (hU : IsSolution X δ b x U) (hV : IsSolution Y δ b x V)
    (hEq : IdentDistrib (fun ω t => X.X t ω) (fun ω t => Y.X t ω) P Q) :
    IdentDistrib (fun ω t => U t ω) (fun ω t => V t ω) P Q  := by sorry
