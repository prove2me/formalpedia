-- Prove2me | Theorems.hex_42.hex_96.Thm_RefractedLevy2010_Bridges_poissonGridInterpolantsCTight
-- name    : RefractedLevy2010.Bridges.poissonGridInterpolantsCTight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:51:17.071536+00:00
-- url     : https://prove2.me/theorems/429609e7-5fda-54ab-b3e5-02d065bace27
-- title:
--   C-tight diffusion-scale Poisson polygonal paths
-- statement:
--   C-tight diffusion-scale Poisson polygonal paths.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Definitions.hex_30.hex_80.Def_DurrettProbability_Donsker
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy ManyServerQED.Scheduling DurrettProbability
open RankBasedSDI.LoadBalancing
open scoped NNReal ENNReal Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.poissonGridInterpolantsCTight {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) :
    let L (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
      let u := (n:ℝ)^2*t
      let k : ℝ := (⌊u⌋₊ : ℕ)
      let s := u-k
      ((1-s)*(N ω k-k)+s*(N ω (k+1)-(k+1)))/(n:ℝ)
    IsCTight P L  := by sorry
