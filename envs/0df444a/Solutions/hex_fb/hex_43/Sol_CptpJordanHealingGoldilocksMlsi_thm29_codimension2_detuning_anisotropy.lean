-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm29_codimension2_detuning_anisotropy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:06:56.78057+00:00
-- url     : https://prove2.me/submissions/30831f95-e89a-4fda-bdda-521d13e45be3

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE
import Theorems.hex_5f.hex_e2.Thm_CptpJordanHealingGoldilocksMlsi_thm04_healing_weights_isotropy_all_N
import Theorems.hex_5f.hex_41.Thm_CptpJordanHealingGoldilocksMlsi_thm05_healing_weights_uniqueness_N_ge_3

open CptpJordanHealingGoldilocksMlsi

theorem solution (N g dd2 dp2 : Int)
    (hN : N ≥ 3) (hg : g > 0) :
    (hInfCross4 N g (1 + dd2) (1 + dp2) = hInfRad4 N g ∧
     hInfPerp4 N g (1 + dp2) = hInfRad4 N g) ↔ (dd2 = 0 ∧ dp2 = 0) := by
  constructor
  · intro ⟨hCr, hPp⟩
    have ⟨h1, h2⟩ := thm05_healing_weights_uniqueness_N_ge_3 N g (1 + dd2) (1 + dp2) hN hg hCr hPp
    omega
  · intro ⟨hd, hp⟩
    subst hd; subst hp
    exact thm04_healing_weights_isotropy_all_N N g
