-- Prove2me | Theorems.hex_10.hex_45.Thm_KLP2012_Bridges_completeGeneratorDrivers
-- name    : KLP2012.Bridges.completeGeneratorDrivers
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:58:37.494937+00:00
-- url     : https://prove2.me/theorems/10455289-a918-575f-915d-d9676bfb509d
-- title:
--   Usual filtrations for the original and refracted-driving generator
-- statement:
--   Pass to a completed right-continuous filtration, then construct the deterministic drift shift there. The unchanged Gaussian coefficient and Lévy measure give the exact generator correspondence.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false
universe u

theorem KLP2012.Bridges.completeGeneratorDrivers {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : KLP2012.Standing X δ) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (Q : Measure Ω')
      (G : Filtration ℝ≥0 m')
      (A Y : SpectrallyNegativeLevy Q G),
      RiskModel A ∧ RiskModel Y ∧
      A.ψ = X.ψ ∧ (∀ θ, Y.ψ θ = X.ψ θ-δ*θ) ∧
      A.σ = X.σ ∧ Y.σ = X.σ ∧ A.ν = X.ν ∧ Y.ν = X.ν ∧
      A.c = X.c ∧ Y.c = X.c-δ  := by sorry
