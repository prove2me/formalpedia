-- Prove2me | Theorems.hex_40.hex_92.Thm_HKOT23_GKKT_spectral_truncation_tail_traceNorm
-- name    : HKOT23.GKKT.spectral_truncation_tail_traceNorm
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:36:55.083613+00:00
-- url     : https://prove2.me/theorems/4092d2da-af54-5125-9ab4-f3dcb3d1439f
-- title:
--   Exact trace norm of a density-matrix spectral truncation tail
-- statement:
--   Let $\sigma\in M_d(\mathbb C)$ be positive semidefinite with trace one. For any spectral index $i$, let $\lambda_i$ be its eigenvalue and $q_i$ the corresponding normalized eigenvector from the chosen Hermitian eigenbasis. Then
--   $$\|\sigma-\lambda_iq_iq_i^*\|_1=1-\lambda_i.$$
--   The index need not select a largest eigenvalue.
--
--   This computes the trace error after retaining one spectral component, as used in pure-state reconstruction.
-- source:
--   Local proved source: [Solutions/HKOT23RankOneTruncation.lean, lines 39–56](/home/krivi/internship/lean/Solutions/HKOT23RankOneTruncation.lean:39) (source module Solutions.HKOT23RankOneTruncation). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.spectral_truncation_tail_traceNorm {d : ℕ}
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (htrace : σ.trace=1) (i : Fin d) :
    WildeQIT.traceNorm (σ-hσ.isHermitian.eigenvalues i •
      HKOT23.columnProjector hσ.isHermitian.eigenvectorUnitary.val i)=
        1-hσ.isHermitian.eigenvalues i := by sorry
