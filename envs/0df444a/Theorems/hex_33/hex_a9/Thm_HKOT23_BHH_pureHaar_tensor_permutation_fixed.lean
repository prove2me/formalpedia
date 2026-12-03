-- Prove2me | Theorems.hex_33.hex_a9.Thm_HKOT23_BHH_pureHaar_tensor_permutation_fixed
-- name    : HKOT23.BHH.pureHaar_tensor_permutation_fixed
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:02.49883+00:00
-- url     : https://prove2.me/theorems/33a9ae8a-d486-5c82-bcce-cb1e378f300a
-- title:
--   Haar pure-state tensor moments are fixed by tensor permutations
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis in dimension $d$, and let $r\in\mathbb N$. Write $M_r=\operatorname{pureHaarTensorMatrix}(H,r)$ for the entrywise integral of $(vv^*)^{\otimes r}$ under the pure Haar law. For every tensor-factor permutation $\pi\in S_r$,
--   $$\operatorname{permutationOp}(d,r,\pi)M_r=M_r.$$
--
--   This places the pure-state Haar moment in the symmetric tensor sector and supports its exact normalization.
-- source:
--   Local proved source: [Solutions/HKOT23HaarSymmetricNormalizer.lean, lines 70–86](/home/krivi/internship/lean/Solutions/HKOT23HaarSymmetricNormalizer.lean:70) (source module Solutions.HKOT23HaarSymmetricNormalizer). Local tensor-symmetry lemma for the Schur–Weyl normalization of Haar pure-state moments; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_70.hex_2b.Thm_HKOT23_BHH_permutation_mul_matrix
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem HKOT23.BHH.pureHaar_tensor_permutation_fixed {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (π : Equiv.Perm (Fin r)) :
    permutationOp d r π*HKOT23.BHH.pureHaarTensorMatrix H r=HKOT23.BHH.pureHaarTensorMatrix H r := by sorry
