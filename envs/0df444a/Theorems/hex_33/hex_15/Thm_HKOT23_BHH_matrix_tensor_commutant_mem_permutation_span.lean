-- Prove2me | Theorems.hex_33.hex_15.Thm_HKOT23_BHH_matrix_tensor_commutant_mem_permutation_span
-- name    : HKOT23.BHH.matrix_tensor_commutant_mem_permutation_span
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:09:31.957213+00:00
-- url     : https://prove2.me/theorems/33152186-f6eb-50f2-925d-f2825fac889e
-- title:
--   The commutant of all matrix tensor powers is the permutation span
-- statement:
--   Let $d,r\in\mathbb N$ and let $T$ be an operator on $(\mathbb C^d)^{\otimes r}$. If
--   $$A^{\otimes r}T=TA^{\otimes r}\quad\text{for every }A\in\mathbb C^{d\times d},$$
--   then $T$ lies in $\operatorname{span}_{\mathbb C}\{P_\pi:\pi\in S_r\}$, where $P_\pi$ permutes the tensor factors. This is the matrix-tensor commutant direction of the finite-dimensional Schur–Weyl argument.
-- source:
--   Local Lean source: `Solutions/HKOT23TensorPowerCommutantSpan.lean`, lines 37–54 (module `Solutions.HKOT23TensorPowerCommutantSpan`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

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
import Theorems.hex_1b.hex_b2.Thm_HKOT23_BHH_permutation_commutant_mem_matrix_tensor_span
import Theorems.hex_5a.hex_4a.Thm_HKOT23_BHH_tensor_permutation_double_commutant
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem HKOT23.BHH.matrix_tensor_commutant_mem_permutation_span {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ A : Matrix (Fin d) (Fin d) ℂ,tensorPower A r*T=T*tensorPower A r) :
    T ∈ Submodule.span ℂ (Set.range (permutationOp d r)) := by sorry
