-- Prove2me | Theorems.hex_2d.hex_da.Thm_QStab_Sec9_Cells_cw1
-- name    : QStab.Sec9.Cells.cw1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-17T01:26:36.233823+00:00
-- url     : https://prove2.me/theorems/2dda40a1-8b4c-5583-8c2c-785ef00b62fb
-- title:
--   Level-one escape: W1 g > 2/3 forces some |fc g {i}| > 1/6 (contrapositive of a Proved card)
-- statement:
--   If g is Boolean and its level-one weight W1 g exceeds 2/3, then some level-one Fourier coefficient fc g {i} has absolute value strictly larger than 1/6.  This is the contrapositive of the Proved platform card SymQStab.Nine.levelOneCapSixthCoeff: it introduces no new mathematics and no new assumption.
-- source:
--   google-research/symmetric-q-stability-lean @ d891d0d792fccc54fb9d4cd7a61ac6756678141d (Apache-2.0); Javanmard-Mirrokni-Woodruff, arXiv:2612.11578, Section 9.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_74.hex_cd.Thm_SymQStab_Nine_levelOneCapSixthCoeff

theorem QStab.Sec9.Cells.cw1 :
∀ (N : ℕ) (g : (Fin N → Bool) → ℝ),
    SymQStab.Spec.IsBoolean g → 2 / 3 < SymQStab.Structure.W1 g →
    ∃ i : Fin N, 1 / 6 < |SymQStab.Structure.fc g {i}| := by
  sorry
