-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.net0O2_headW_fixed_widths
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T20:45:23.975303+00:00
-- url     : https://prove2.me/submissions/57aafedd-eb7f-4150-b0e0-dfe980506605
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_e0.hex_d4.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun2
import Definitions.hex_cb.hex_4b.Def_IntMul_Kappa_R8_Data_BitOppbankHist
import Theorems.hex_86.hex_3e.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_headW_ec_width1
import Theorems.hex_91.hex_7c.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_headW_ex_ei_width22
import Theorems.hex_97.hex_13.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_headW_en_width484
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet2

theorem solution (w : ℕ) (hw : w = 1 ∨ w = 22 ∨ w = 484) :
    (net0O.edges.filter
        (fun e : Edge 529 =>
          decide ((Option.map (fun ρ : ℕ × ℕ × ℕ => ρ.2.2) e.runs.head?).getD 0 = w))).length =
      ((oppbankHist.filter (fun p : ℕ × ℕ => decide (p.1 = w))).map (fun p => p.2)).sum := by
  rcases hw with h | h | h
  · subst h; exact net0O2_headW_ec_width1
  · subst h; exact net0O2_headW_ex_ei_width22
  · subst h; exact net0O2_headW_en_width484
