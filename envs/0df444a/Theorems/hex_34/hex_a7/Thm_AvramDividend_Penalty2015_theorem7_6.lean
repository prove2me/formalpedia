-- Prove2me | Theorems.hex_34.hex_a7.Thm_AvramDividend_Penalty2015_theorem7_6
-- name    : AvramDividend.Penalty2015.theorem7_6
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:22:47.869306+00:00
-- url     : https://prove2.me/theorems/34a76736-1ca0-5341-9d74-957a04f6e00c
-- title:
--   Theorem 7.6 (Local optimality of the mixed policy)
-- statement:
--   Comparing the dividend stopping boundary with the waiting-only boundary selects the locally optimal mixed strategy. Below the selected upper level the optimal value is the stopping reward up to the stopping boundary and its shifted Gerber–Shiu function above that boundary.
--
--   This conditional result retains the original strong mixed-reward hypothesis (7.6). Its derivation from a general positive-fee first band is not supplied by the corrected Lemma 7.1.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Theorem 7.6.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem theorem7_6 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f) :
    let A := mixedAlpha L q K W f
    let B := waitingAlpha L q W f
    ((K = 0 ∨ (0 < K ∧ A ≤ B)) → A < ⊤ ∧
      ∃ l b : ℝ, IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l b ∧
        ∀ x ∈ Icc 0 b, mixedValue L q K f x = actualMixedBand L q K f A.toReal l b x ∧
          mixedValue L q K f x = (if x < A.toReal then f x
            else shiftedGerber L q W f A.toReal (x - A.toReal))) ∧
    ((0 < K ∧ B < A) → B < ⊤ ∧
      ∃ b : ℝ, IsLastWaiting L q W f B.toReal b ∧
        ∀ x ∈ Icc 0 b, mixedValue L q K f x = actualWaiting L q K f B.toReal b x ∧
          mixedValue L q K f x = (if x < B.toReal then f x
            else shiftedGerber L q W f B.toReal (x - B.toReal))) := by
  sorry

end AvramDividend.Penalty2015
