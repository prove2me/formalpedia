-- Prove2me | Theorems.hex_2b.hex_d8.Thm_HKOT23_GKKT_uniform_overlap_mean
-- name    : HKOT23.GKKT.uniform_overlap_mean
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:19.628951+00:00
-- url     : https://prove2.me/theorems/2bd8e64f-92cf-50a7-a633-564d1ccf04db
-- title:
--   Mean squared overlap under the uniform pure-state measurement law
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis, and let $u,z\in\mathbb C^d$ be unit vectors. If $v$ is distributed according to $\operatorname{uniformLaw}(H,uu^*)$, then
--   $$\mathbb E\,|\langle z,v\rangle|^2=\frac{1+|\langle u,z\rangle|^2}{d+1}.$$
--   Here vector coordinates from the measurement law are identified with Euclidean vectors in the inner product.
--
--   This determines the centering term for the scalar Bernstein observable.
-- source:
--   Local proved source: [Solutions/HKOT23UniformOverlapMean.lean, lines 72–104](/home/krivi/internship/lean/Solutions/HKOT23UniformOverlapMean.lean:72) (source module Solutions.HKOT23UniformOverlapMean). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_23.hex_d8.Def_HKOT23Verified_Def_HKOT23_TensorHeadTail
import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
import Definitions.hex_5a.hex_c3.Def_HKOT23Verified_HKOT23BHHTwoPermutationOverlap
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_20.hex_df.Thm_HKOT23_GKKT_uniform_pure_expectation
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar uniformLaw outer tensorPower permutationOp)

theorem HKOT23.GKKT.uniform_overlap_mean {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1) :
    (∫ v,Complex.normSq (inner ℂ z (WithLp.toLp 2 v))
      ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))=
      (1+Complex.normSq (inner ℂ u z))/((d:ℝ)+1) := by sorry
