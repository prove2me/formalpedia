-- Prove2me | Theorems.hex_2c.hex_31.Thm_HKOT23_BHH_patternControlUnitary_circuit
-- name    : HKOT23.BHH.patternControlUnitary_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:54.712886+00:00
-- url     : https://prove2.me/theorems/2c3123e7-473a-5f6e-a82e-da687a4939f0
-- title:
--   Exact circuit realization of an arbitrary control pattern
-- statement:
--   Let $n\in\mathbb N$, let $p\in\{0,1\}^n$ be a control pattern, and let $U\in\mathrm U(2)$. There exists a circuit $c$ over $\operatorname{gates12}$ on $n+1$ qubits such that
--   $$\operatorname{unitary}(c)=\operatorname{patternControlUnitary}(p,U).$$
--   The right-hand operator applies $U$ to the target precisely when the control register equals $p$, and acts as the identity on the other control patterns.
--
--   This allows exact synthesis with controls on either Boolean value.
-- source:
--   Local proved source: [Solutions/HKOT23PatternControlledGate.lean, lines 86–89](/home/krivi/internship/lean/Solutions/HKOT23PatternControlledGate.lean:86) (source module Solutions.HKOT23PatternControlledGate). Barenco et al., Elementary gates for quantum computation, https://arxiv.org/abs/quant-ph/9503016; local exact-generation support for BHH16 Lemma 17 and HKOT23 Appendix C.

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_3c.hex_41.Def_HKOT23Verified_HKOT23PatternControlledGate
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_4b.hex_b2.Thm_HKOT23_BHH_generated_small_gate_circuit
import Theorems.hex_3d.hex_57.Thm_HKOT23_BHH_multiControlUnitary_mem_smallGate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.patternControlUnitary_circuit {n : ℕ} (pat : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ c : Circuit QuantumLTF.Membership.gates12 (n+1),c.unitary=(HKOT23.BHH.patternControlUnitary pat U).val := by sorry
