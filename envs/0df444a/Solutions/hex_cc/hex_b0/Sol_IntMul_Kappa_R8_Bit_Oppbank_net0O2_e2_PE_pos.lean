-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.net0O2_e2_PE_pos
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T19:14:47.951775+00:00
-- url     : https://prove2.me/submissions/a48ac828-d73c-4c8b-a72b-a8e56154d4fd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_e0.hex_d4.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun2
import Definitions.hex_b8.hex_f3.Def_IntMul_Kappa_R8_Data_BitOppbankOneRunPE2
import Theorems.hex_07.hex_8b.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_e2_K_idem
import Theorems.hex_8b.hex_96.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_e2_K_rank
import Theorems.hex_f7.hex_c8.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_e2_K_pivs
import Theorems.hex_70.hex_0d.Thm_IntMul_Kappa_R8_Bit_Oppbank_rkC_lt_529
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet2
open IntMul.Kappa.R8.Bit.Oppbank.OneRunPE2
open IntMul.Kappa.R8.Bit.Oppbank.Pnd
open Matrix

theorem solution (a o c : ℕ) (ha : a < v) (ho : o < codeBound) (hc : c < codeBound)
    (hr : 0 < rkC o c) :
    ∃ e, OneRunNet2.PE (K S0 Si0 (Pl a) (Dm o c)) (oneRun (rkC o c)) e :=
  oneRun_of_pivs (rkC o c) hr (rkC_lt_529 o c)
    (K S0 Si0 (Pl a) (Dm o c))
    (net0O2_e2_K_idem a o c ha ho hc hr)
    (net0O2_e2_K_rank a o c ha ho hc hr)
    (net0O2_e2_K_pivs a o c ha ho hc hr)
