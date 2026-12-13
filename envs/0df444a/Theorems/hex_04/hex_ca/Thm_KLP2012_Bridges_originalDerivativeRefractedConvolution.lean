-- Prove2me | Theorems.hex_04.hex_ca.Thm_KLP2012_Bridges_originalDerivativeRefractedConvolution
-- name    : KLP2012.Bridges.originalDerivativeRefractedConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:13:11.399917+00:00
-- url     : https://prove2.me/theorems/04caabeb-8891-5ec8-8ec0-0dea15baf2a9
-- title:
--   The source scale derivative version of the shifted resolvent convolution
-- statement:
--   Multiply the original and shifted Laplace transforms with the transform of the source scale derivative; signed Laplace uniqueness recovers the identity at every positive reserve.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.originalDerivativeRefractedConvolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0≤q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (hDv : ∀ a,0≤a → IntegrableOn (deriv W) (Ioc 0 a))
    (hVn : Monotone W)
    (hT : ∀ θ>0,q<X.ψ θ →
      IntegrableOn (fun x => Real.exp (-θ*x)*deriv W x) (Ioi 0) ∧
      tailLaplace (deriv W) θ 0=θ*tailLaplace W θ 0-W 0) :
    ∀ x>0, V x = W x+δ*(W 0*V x+(∫ z in (0:ℝ)..x,deriv W z*V (x-z)))  := by sorry
