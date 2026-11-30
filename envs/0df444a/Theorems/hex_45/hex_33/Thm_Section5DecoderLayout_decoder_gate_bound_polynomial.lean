-- Prove2me | Theorems.hex_45.hex_33.Thm_Section5DecoderLayout_decoder_gate_bound_polynomial
-- name    : Section5DecoderLayout.decoder_gate_bound_polynomial
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:53:38.711532+00:00
-- url     : https://prove2.me/theorems/4533c858-f5ec-5af5-ad66-add38b537465
-- title:
--   Polynomial envelope for the canonical decoder gate bound
-- statement:
--   Let N,b,f be natural numbers and P a real number satisfying P≥1, N+1≤P, b+1≤P and f+2≤P. Let G(N,b,f) be the canonical decoder gate-count expression defined in the source, combining column-score arithmetic, maximum-record selection, real/imaginary selection and fixed-point output. Then
--
--   $$G(N,b,f)≤500P^5.$$
-- source:
--   Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5. Original auxiliary complexity bound. Exact formalization: Solutions/Section5DecoderGateBound.lean, lines 8–10; the gate-count expression is defined in Solutions/Section5IntegerDirectionCircuit.lean, lines 10–14.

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
import Definitions.hex_9c.hex_cc.Def_Section5Verified_Section5DecoderLayout
import Definitions.hex_50.hex_61.Def_Section5Verified_Section5IntegerDirectionCircuit
import Mathlib
set_option autoImplicit false
namespace Section5DecoderLayout
end Section5DecoderLayout
open Section5DecoderLayout

theorem Section5DecoderLayout.decoder_gate_bound_polynomial (N b f : ℕ) (P : ℝ) (hP : 1 ≤ P)
    (hn : ((N+1:ℕ):ℝ) ≤ P) (hb : ((b+1:ℕ):ℝ) ≤ P) (hf : ((f+2:ℕ):ℝ) ≤ P) :
    (Section5DecoderLayout.decoderGateBound N b f:ℝ) ≤ 500*P^5 := by sorry
