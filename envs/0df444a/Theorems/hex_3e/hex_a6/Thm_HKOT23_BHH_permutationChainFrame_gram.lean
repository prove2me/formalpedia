-- Prove2me | Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
-- name    : HKOT23.BHH.permutationChainFrame_gram
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:58.292671+00:00
-- url     : https://prove2.me/theorems/3ea6f21d-0ab2-5908-bb7e-a5722fbe5d71
-- title:
--   The chain permutation-frame Gram matrix has the global dimension
-- statement:
--   Let $d\ge1$ and $r,n\in\mathbb N$. Let $v_\pi=\operatorname{permutationVector}(d,r,\pi)$ for $\pi\in S_r$, and let $B$ be the matrix whose $\pi$th column is $v_\pi^{\otimes n}$. Then
--   $$B^*B=\operatorname{permutationGramMatrix}(d^n,r).$$
--   Thus the Gram matrix of the tensor-chain vectors is exactly the Gram matrix of normalized permutation vectors in dimension $d^n$.
--
--   This transports single-site Gram estimates to a chain of $n$ sites.
-- source:
--   Local proved source: [Solutions/HKOT23BHHChainQuasiOrthogonality.lean, lines 24–38](/home/krivi/internship/lean/Solutions/HKOT23BHHChainQuasiOrthogonality.lean:24) (source module Solutions.HKOT23BHHChainQuasiOrthogonality). BHH16 chain Gram construction and quasi-orthogonality estimates (54)–(55); BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)

theorem HKOT23.BHH.permutationChainFrame_gram {d : ℕ} (hd : 0 < d) (r n : ℕ) :
    (HKOT23.BHH.permutationChainFrameMatrix d r n).conjTranspose*HKOT23.BHH.permutationChainFrameMatrix d r n=
      HKOT23.BHH.permutationGramMatrix (d^n) r := by sorry
