-- Prove2me | Theorems.hex_08.hex_d8.Thm_Section5DecoderLayout_record_matrix_read
-- name    : Section5DecoderLayout.record_matrix_read
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:51:32.533336+00:00
-- url     : https://prove2.me/theorems/08d87981-89fb-5b1a-9cf1-c1829fa5a783
-- title:
--   Canonical record decoding agrees with final matrix-stage decoding
-- statement:
--   For any natural N,K,b,f and any basis string z on the canonical decoder layout, reading the real and imaginary fields of its column records gives exactly the signed integer matrix in the last matrix stage: $$\operatorname{recordMatrix}(z)=\operatorname{signedMatrix}(\text{stage }K,z).$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5DecoderLayoutLaws.lean, lines 82–84.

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
import Definitions.hex_3c.hex_cb.Def_Section5Verified_Section5ComplexMatrixCircuit
import Definitions.hex_9c.hex_cc.Def_Section5Verified_Section5DecoderLayout
import Definitions.hex_7e.hex_0b.Def_Section5Verified_Section5ExactMatrixPowerCircuit
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_02.hex_af.Def_Section5Verified_Section5ScoredColumnMatrix
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router
open QuantumLTF.Membership.Supplement.LcgSym54
namespace Section5DecoderLayout
end Section5DecoderLayout
open Section5DecoderLayout

theorem Section5DecoderLayout.record_matrix_read {N K b f : ℕ} (z : Qubits (Section5DecoderLayout.width N K b f)) :
    section5_record_integer_matrix Section5DecoderLayout.records (Section5DecoderLayout.realField N b) (Section5DecoderLayout.imagField N b) z=
      section5_signed_matrix_read (Section5DecoderLayout.matrix (f:=f) (Fin.last K)) z := by sorry
