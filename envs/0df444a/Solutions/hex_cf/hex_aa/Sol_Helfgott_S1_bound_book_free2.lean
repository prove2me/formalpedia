-- Prove2me | solution 1 for Helfgott.S1_bound_book_free2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T12:14:31.462432+00:00
-- url     : https://prove2.me/submissions/211a2a0a-96a3-4f3f-9928-b58e944d7d60

import Mathlib
import Definitions.hex_c7.hex_81.Def_V2T41c_S1Bound_free
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Theorems.hex_67.hex_a5.Thm_Helfgott_T2_le_book
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book

set_option maxHeartbeats 1000000

open Real Finset MeasureTheory
open TernaryGoldbach.Prelim

instance t2InputsS1 : TernaryGoldbach.MinorArcs.T2Inputs :=
  ⟨fun {S} hS => Helfgott.T2_le_book hS⟩

open TernaryGoldbach.MinorArcs

theorem solution {x U W : ℝ} (hx : 0 < x) (hW : 0 < W) (hU : 1 ≤ U) :
    TernaryGoldbach.MinorArcs.S1 x U W ≤ x / W * TernaryGoldbach.MinorArcs.H2 (x / (W * U)) +
      1.27 * (riemannZeta (3 / 2)).re ^ 3 * x ^ (3 / 2 : ℝ) / (W ^ (3 / 2 : ℝ) * U) :=
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  S1_bound hx hW hU
