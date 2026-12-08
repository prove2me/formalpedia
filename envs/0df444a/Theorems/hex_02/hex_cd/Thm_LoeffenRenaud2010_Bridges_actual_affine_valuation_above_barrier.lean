-- Prove2me | Theorems.hex_02.hex_cd.Thm_LoeffenRenaud2010_Bridges_actual_affine_valuation_above_barrier
-- name    : LoeffenRenaud2010.Bridges.actual_affine_valuation_above_barrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:28:35.045751+00:00
-- url     : https://prove2.me/theorems/02cdfe0f-70fd-5293-81b0-f78e5afd19b8
-- title:
--   The affine barrier value above the barrier equals initial excess plus boundary value
-- statement:
--   The affine barrier value above the barrier equals initial excess plus boundary value.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LeftRightNhds
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_valuation_above_barrier {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K b x : ℝ)
    (hb : 0 ≤ b) (hbx : b < x)
    (hboundary : LoeffenRenaud2010.strategyValue X q b S K (barrierStrategy X b b) =
      (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b b : EReal)) :
    LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
    LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal) := by
  sorry
