-- Prove2me | Theorems.hex_27.hex_99.Thm_KLP2012_Bridges_zeroThresholdValue
-- name    : KLP2012.Bridges.zeroThresholdValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:34:50.546315+00:00
-- url     : https://prove2.me/theorems/2799eb1c-ba57-5955-b576-cfa969c4a18d
-- title:
--   At threshold zero the refraction value reduces to the shifted q-scale expression
-- statement:
--   At threshold zero the refraction value reduces to the shifted q-scale expression.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

import Definitions.hex_c3.hex_38.Def_KLP2012_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem KLP2012.Bridges.zeroThresholdValue {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ x q r : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hx : 0<x) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : RefractedLevy2010.IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hr : RefractedLevy2010.IsRoot (fun θ=>X.ψ θ-δ*θ) q r) :
    KLP2012.refractionValue V W q δ r 0 x= -δ*(∫ y in (0:ℝ)..x,V y)+δ/r*V x  := by sorry
