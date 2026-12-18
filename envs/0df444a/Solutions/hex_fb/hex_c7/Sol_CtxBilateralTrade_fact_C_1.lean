-- Prove2me | solution 1 for CtxBilateralTrade.fact_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:28:05.05747+00:00
-- url     : https://prove2.me/submissions/5f090c59-9fb7-49c2-b511-b631dd355fb1

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise
open CtxBilateralTrade

theorem solution (d : ℕ) (K : Set (Euc d)) (γ : ℝ) (hγ : 0 < γ) :
    MeasureTheory.volume (γ • K) = ENNReal.ofReal (γ ^ d) * MeasureTheory.volume K := by
  rw [MeasureTheory.Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (pow_pos hγ d)]
