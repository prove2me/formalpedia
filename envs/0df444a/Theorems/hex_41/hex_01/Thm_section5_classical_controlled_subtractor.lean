-- Prove2me | Theorems.hex_41.hex_01.Thm_section5_classical_controlled_subtractor
-- name    : section5_classical_controlled_subtractor
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:53:15.840976+00:00
-- url     : https://prove2.me/theorems/41010a9e-71a9-5bc1-aa9c-c7c741e743ee
-- title:
--   Clean controlled variable-register subtraction
-- statement:
--   For every natural width w there is a reversible circuit on 3w+2 wires with a control, two w-bit registers and w+1 clean ancillas, implementing controlled in-place subtraction and restoring the ancillas: $$|c,a,b,0^{w+1}\rangle\mapsto|c,a,b-c a\bmod2^w,0^{w+1}\rangle,\qquad|C|\le24w.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5ControlledArithmetic.lean, lines 43–47. Arithmetic dependencies reuse Robin Kothari’s accepted proof, Prove2Me submission 0ac99132-8635-4775-91de-dd0ad0e55353 (Apache-2.0), in Solutions/Section5LcgArithmeticFoundation.lean; that copied foundation is not a new contribution.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_2b.hex_b1.Def_Section5Verified_Section5ClassicalArithmeticRealization
import Definitions.hex_a3.hex_ce.Def_Section5Verified_Section5ClassicalGateFoundation
import Definitions.hex_8f.hex_45.Def_Section5Verified_Section5LcgArithmeticFoundation
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Mathlib
import Theorems.hex_b4.hex_dc.Thm_Aux_w54_arith_ctrlAddInPlaceCircuit_implements
import Theorems.hex_41.hex_27.Thm_Aux_w54_arith_ctrlAddInPlaceFn_ctrlSubInPlaceFn
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router

theorem section5_classical_controlled_subtractor (w : ℕ) :
    ∃ c : Circuit gatesRev ((1+w+w)+(w+1)), c.size ≤ 24*w ∧
      ∀ x : Qubits (1+w+w),
        act c.unitary (ket (padZero (1+w+w) (w+1) x))=
          ket (padZero (1+w+w) (w+1) (Aux_w54_arith.ctrlSubInPlaceFn w x)) := by sorry
