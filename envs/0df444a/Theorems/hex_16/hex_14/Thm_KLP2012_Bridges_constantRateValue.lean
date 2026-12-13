-- Prove2me | Theorems.hex_16.hex_14.Thm_KLP2012_Bridges_constantRateValue
-- name    : KLP2012.Bridges.constantRateValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:34:49.126007+00:00
-- url     : https://prove2.me/theorems/16148b41-e86b-53ac-b7ea-d5f4d71da918
-- title:
--   Immediate constant cap pays the zero-threshold value
-- statement:
--   Subtract the deterministic rate from the driver. Integrating the discounted constant cap until strict ruin reduces the cash value to the exact shifted lower-exit transform.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.constantRateValue {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q p φ : ℝ) (hδ : KLP2012.Standing X δ) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : KLP2012.IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hp : KLP2012.IsRoot X.ψ q p)
    (hφ : KLP2012.IsRoot (fun θ=>X.ψ θ-δ*θ) q φ)
    (x : ℝ) (hx : 0≤x) :
    KLP2012.AdmissibleRate X x δ (fun _ _=>δ) ∧
    KLP2012.strategyValue X q x δ (fun _ _=>δ)=KLP2012.refractionValue V W q δ φ 0 x  := by sorry
