-- Prove2me | solution 2 for IntMul.Kappa.R8.Bit.Oppbank.net0O2_hist_eq_oppbank
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T17:56:57.181996+00:00
-- url     : https://prove2.me/submissions/2d0270cd-e95a-4f8d-9334-6ab639fc17d9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ef.hex_f2.Def_IntMul_KappaFramework
import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_e0.hex_d4.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun2
import Definitions.hex_a4.hex_de.Def_IntMul_Kappa_R8_Data_BitOppbankOneRunMom2
import Definitions.hex_cb.hex_4b.Def_IntMul_Kappa_R8_Data_BitOppbankHist
import Theorems.hex_5c.hex_dd.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_net_mom
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open IntMul.Kappa
open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet2
open IntMul.Kappa.R8.Bit.Oppbank.OneRunMom2
open IntMul.Kappa.R8.Bit.Oppbank

theorem solution :
    ∀ τ : ℝ, histMoment net0O.hist 529 τ = histMoment oppbankHist 529 τ :=
  fun τ => (hist_mom_net0O τ).trans (net0O2_net_mom τ)
