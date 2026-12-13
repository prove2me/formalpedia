-- Prove2me | Theorems.hex_1e.hex_05.Thm_KLP2012_Bridges_levyControlledErrorTendsZero
-- name    : KLP2012.Bridges.levyControlledErrorTendsZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:33:52.374864+00:00
-- url     : https://prove2.me/theorems/1e050dfd-8be2-5e5b-9bba-8cb724194940
-- title:
--   The expected bounded small-time mesh error vanishes
-- statement:
--   Use right continuity at time zero and dominated convergence for the uniformly bounded Taylor error.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.levyControlledErrorTendsZero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (M L δ : ℝ) (hM : 0≤M) (hL : 0≤L) (hδ : 0≤δ) :
    Tendsto (fun t : ℝ≥0=>∫ ω,min (2*M) (L*(‖X.X t ω‖+δ*(t:ℝ))) ∂P)
      (𝓝 0) (𝓝 0)  := by sorry
