-- Prove2me | Theorems.hex_3d.hex_fc.Thm_section5_decoder_parameters_polynomial
-- name    : section5_decoder_parameters_polynomial
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:45:47.559359+00:00
-- url     : https://prove2.me/theorems/3dfcfe87-5fef-441b-bc0c-b3e0d65338c5
-- title:
--   Polynomial bounds on decoder parameters
-- statement:
--   Let n≥1 and 0<ε<1. For the source's explicit iteration count k, fractional precision f and signed integer width b at parameters (n,ε), $$k\le801n/\varepsilon,\qquad f\le1750(n/\varepsilon)^2,\qquad b\le2000000(n/\varepsilon)^3.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5DyadicDecoderParameters.lean, lines 60–64.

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
import Definitions.hex_fa.hex_c6.Def_Section5Verified_Section5ReconstructionPrecision
import Mathlib
set_option autoImplicit false

theorem section5_decoder_parameters_polynomial (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    (section5_decoder_iterations n ε:ℝ) ≤ 801*(n/ε) ∧
      (section5_decoder_fraction_bits n ε:ℝ) ≤ 1750*(n/ε)^2 ∧
      (section5_decoder_integer_width n ε:ℝ) ≤ 2000000*(n/ε)^3 := by sorry
