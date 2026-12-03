-- Prove2me | Theorems.hex_3b.hex_d5.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_range_permutationSpan
-- name    : HKOT23.BHH.canonicalHaarMomentMatrix_range_permutationSpan
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:07.925499+00:00
-- url     : https://prove2.me/theorems/3bd5b553-2f93-5aa5-ba23-7703eea72379
-- title:
--   The canonical Haar moment range is the permutation moment span
-- statement:
--   For natural numbers $d,k$, let $H_{d,k}=\operatorname{canonicalHaarMomentMatrix}(d,k)$ be the matrix of the canonical Haar average of the formalized moment representation, whose tensor order is $k+1$. Let $V_{d,k}=\operatorname{permutationMomentSpan}(d,k)$ be the complex span of the corresponding vectorized tensor-factor permutation operators. Then
--   $$\operatorname{ran}(H_{d,k})=V_{d,k}.$$
--
--   This gives the concrete range description of the global Haar moment projection used to compare local ground spaces with Schur–Weyl invariants.
-- source:
--   Local proved source: [Solutions/HKOT23GlobalHaarProjectionSpan.lean, lines 36–49](/home/krivi/internship/lean/Solutions/HKOT23GlobalHaarProjectionSpan.lean:36) (source module Solutions.HKOT23GlobalHaarProjectionSpan). Local finite-dimensional Schur–Weyl/commutant derivation for BHH16 Lemma 17; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_fe.hex_98.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_fixed_iff_permutationSpan
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.canonicalHaarMomentMatrix_range_permutationSpan (d k : ℕ) :
    LinearMap.range (HKOT23.BHH.canonicalHaarMomentMatrix d k).mulVecLin=HKOT23.BHH.permutationMomentSpan d k := by sorry
