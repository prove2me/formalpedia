-- Prove2me | Theorems.hex_1b.hex_b2.Thm_HKOT23_BHH_permutation_commutant_mem_matrix_tensor_span
-- name    : HKOT23.BHH.permutation_commutant_mem_matrix_tensor_span
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:15.941159+00:00
-- url     : https://prove2.me/theorems/1bb2bbf8-f33f-5ef1-a6d0-76aaba44e60b
-- title:
--   The permutation commutant is spanned by matrix tensor powers
-- statement:
--   Let $d,r\in\mathbb N$ and let $M$ be a complex operator on $(\mathbb C^d)^{\otimes r}$. If $M$ commutes with every tensor-factor permutation $P_\pi$, then
--   $$M\in\operatorname{span}_{\mathbb C}\{A^{\otimes r}:A\in\mathbb C^{d\times d}\}.$$
--
--   This is the permutation-commutant direction of the finite-dimensional Schur–Weyl argument.
-- source:
--   Local Lean source: `Solutions/HKOT23TensorPowerCommutantSpan.lean`, lines 16–35 (module `Solutions.HKOT23TensorPowerCommutantSpan`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_fb.hex_2f.Def_HKOT23Verified_HKOT23TensorPowerCommutantSpan
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_f4.hex_67.Thm_HKOT23_BHH_permutation_commute_iff_entries
import Theorems.hex_91.hex_91.Thm_HKOT23_BHH_symmetric_word_function_mem_tensor_span
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem HKOT23.BHH.permutation_commutant_mem_matrix_tensor_span {d r : ℕ}
    (M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hM : ∀ π : Equiv.Perm (Fin r),Commute (permutationOp d r π) M) :
    M ∈ Submodule.span ℂ (Set.range (fun A : Matrix (Fin d) (Fin d) ℂ => tensorPower A r)) := by sorry
