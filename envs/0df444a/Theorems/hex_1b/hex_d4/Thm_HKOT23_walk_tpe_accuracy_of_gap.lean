-- Prove2me | Theorems.hex_1b.hex_d4.Thm_HKOT23_walk_tpe_accuracy_of_gap
-- name    : HKOT23.walk_tpe_accuracy_of_gap
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:02.198765+00:00
-- url     : https://prove2.me/theorems/1bd49281-81c8-5244-b32a-dd92562d95bb
-- title:
--   A one-step moment gap gives random-walk tensor-expander accuracy
-- statement:
--   Let $d,k\in\mathbb N$, let $\mu,H$ be probability measures on $\mathrm U(d)$, and assume $H$ is invariant under both left and right multiplication. Write $M_k$ for the averaged moment operator of tensor order $k+1$. Let $g,\varepsilon\in\mathbb R$ satisfy
--   $$\|M_k(\mu)-M_k(H)\|\le1-g,\qquad\varepsilon>0.$$
--   For any $n\in\mathbb N$ with $\log(1/\varepsilon)\le(n+1)g$, the $(n+1)$-step convolution walk law satisfies
--   $$\|M_k(\operatorname{momentWalkLaw}(\mu,n+1))-M_k(H)\|\le\varepsilon.$$
--
--   This translates a spectral contraction for one step into a concrete walk-length bound for moment approximation.
-- source:
--   Local proved source: [Solutions/HKOT23MomentConvolution.lean, lines 69–104](/home/krivi/internship/lean/Solutions/HKOT23MomentConvolution.lean:69) (source module Solutions.HKOT23MomentConvolution). BHH16 Definition 1 moment operator and the convolution-walk contraction step used in HKOT23 Appendix C; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_29.hex_07.Def_HKOT23Verified_HKOT23MomentConvolution
import Definitions.hex_32.hex_ea.Def_HKOT23Verified_HKOT23MomentRepresentationAlgebra
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_20.hex_ac.Thm_HKOT23_BHH_haar_representation_right_fixed
import Theorems.hex_d3.hex_01.Thm_HKOT23_averagedMoment_mconv
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.walk_tpe_accuracy_of_gap (d k : ℕ)
    (μ H : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure H]
    [Measure.IsMulLeftInvariant H] [Measure.IsMulRightInvariant H]
    (gap eps : ℝ) (hgap : ‖averagedMoment d k μ-averagedMoment d k H‖ ≤ 1-gap)
    (heps : 0 < eps) (n : ℕ)
    (hn : Real.log (1/eps) ≤ ((n+1:ℕ):ℝ)*gap) :
    ‖averagedMoment d k (HKOT23.momentWalkLaw μ (n+1))-averagedMoment d k H‖ ≤ eps := by sorry
