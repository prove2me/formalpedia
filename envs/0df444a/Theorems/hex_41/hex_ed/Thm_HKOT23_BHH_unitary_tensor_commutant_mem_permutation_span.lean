-- Prove2me | Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
-- name    : HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:11:12.341395+00:00
-- url     : https://prove2.me/theorems/41edd145-132c-5882-8c28-63d64dd85312
-- title:
--   The unitary tensor-power commutant is the permutation span
-- statement:
--   Let $d,r\in\mathbb N$ and let $T$ act on $(\mathbb C^d)^{\otimes r}$. If
--   $$U^{\otimes r}T=TU^{\otimes r}\quad\text{for every }U\in\mathrm U(d),$$
--   then $T\in\operatorname{span}_{\mathbb C}\{P_\pi:\pi\in S_r\}$, where $P_\pi$ permutes tensor factors. This proves the unitary Schur–Weyl commutant property needed for Haar moment formulas and ground-space identification.
-- source:
--   Local Lean source: `Solutions/HKOT23UnitaryTensorMatrixExtension.lean`, lines 85–91 (module `Solutions.HKOT23UnitaryTensorMatrixExtension`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
import Theorems.hex_33.hex_15.Thm_HKOT23_BHH_matrix_tensor_commutant_mem_permutation_span
import Theorems.hex_f3.hex_73.Thm_HKOT23_BHH_unitary_tensor_commutes_all_matrices
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,tensorPower U.val r*T=T*tensorPower U.val r) :
    T ∈ Submodule.span ℂ (Set.range (IncoherentPurity.Adaptive.permutationOp d r)) := by sorry
