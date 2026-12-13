-- Prove2me | solution 1 for Helfgott.b_piece_1_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T05:45:33.074965+00:00
-- url     : https://prove2.me/submissions/83e20527-3e65-4010-9450-f85e972dd119
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
open TernaryGoldbach.MinorArcs
open Real

theorem solution {L : ℝ} (haL : (17 : ℝ) ≤ L) (hLb : L ≤ 18.78) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  exact TernaryGoldbach.MinorArcs.b_piece_1 haL hLb
