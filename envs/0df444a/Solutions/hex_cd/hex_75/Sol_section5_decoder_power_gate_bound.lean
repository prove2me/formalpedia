-- Prove2me | solution 1 for section5_decoder_power_gate_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T19:53:37.033799+00:00
-- url     : https://prove2.me/submissions/acbf1d51-79bd-483b-ad1c-d6d032bd9b12

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_de.hex_c2.Def_Section5Verified_Section5DyadicDecoderParameters
import Mathlib
import Theorems.hex_3d.hex_fc.Thm_section5_decoder_parameters_polynomial
set_option autoImplicit false
theorem solution (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ((88*n^3*(section5_decoder_integer_width n ε+1)^3)*
      section5_decoder_iterations n ε:ℕ) ≤
        (10:ℝ)^25*((n:ℝ)/ε)^13 := by
  obtain ⟨hk,hf,hb⟩ := section5_decoder_parameters_polynomial n hn ε hε hε'
  let x := (n:ℝ)/ε
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnle : (n:ℝ) ≤ x := by
    apply (le_div_iff₀ hε).mpr
    nlinarith
  have hx : 1 ≤ x := hn1.trans hnle
  have hx0 : 0 ≤ x := by linarith
  have hb1 : (section5_decoder_integer_width n ε:ℝ)+1 ≤ 2000001*x^3 := by
    nlinarith [one_le_pow₀ hx (n:=3)]
  push_cast
  calc
    _ ≤ 88*x^3*(2000001*x^3)^3*(801*x) := by gcongr
    _ = (88*2000001^3*801:ℝ)*x^13 := by ring
    _ ≤ (10:ℝ)^25*x^13 := by gcongr; norm_num
