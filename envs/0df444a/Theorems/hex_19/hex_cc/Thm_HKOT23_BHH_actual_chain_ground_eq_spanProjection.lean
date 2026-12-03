-- Prove2me | Theorems.hex_19.hex_cc.Thm_HKOT23_BHH_actual_chain_ground_eq_spanProjection
-- name    : HKOT23.BHH.actual_chain_ground_eq_spanProjection
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:24:13.021553+00:00
-- url     : https://prove2.me/theorems/19cc5cca-415e-55a7-b24a-06a99fc1bfa0
-- title:
--   The chain ground projector is the permutation tensor-span projector
-- statement:
--   Let $b\ge2$ and $k\in\mathbb N$, and put $r=k+1$. Let $G_{b,k}$ be the spectral ground projector of the adjacent local moment Hamiltonian on $b$ qubits. For $\pi\in S_r$, let $v_\pi=\operatorname{permutationVector}(2,r,\pi)$ be the normalized vectorization of the tensor-factor permutation matrix. If $J$ denotes the coordinate reindexing $\operatorname{momentChainEquiv}(2,k,b)$, then, as continuous operators on the chain coefficient space,
--   $$J G_{b,k}J^{-1}=\operatorname{Proj}_{\operatorname{span}_{\mathbb C}\{v_\pi^{\otimes b}:\pi\in S_r\}}.$$
--
--   This identifies the actual Hamiltonian ground projector with the concrete permutation-span projection used in the BHH16 frame estimates.
-- source:
--   Local proved source: [Solutions/HKOT23GroundSpanTransport.lean, lines 23–39](/home/krivi/internship/lean/Solutions/HKOT23GroundSpanTransport.lean:23) (source module Solutions.HKOT23GroundSpanTransport). BHH16 Lemma 17 and the chain-coordinate transport used for the ground-space projector comparison; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_ce.hex_ab.Thm_HKOT23_BHH_euclidean_frame_support_eq_spanProjection
import Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
import Theorems.hex_ee.hex_1b.Thm_HKOT23_BHH_localGroundProjection_eq_Haar
import Theorems.hex_60.hex_8e.Thm_HKOT23_BHH_permutationMomentProjection_eq_Haar
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.actual_chain_ground_eq_spanProjection {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (section5_reindex_hom (HKOT23.BHH.momentChainEquiv 2 k b) (HKOT23.BHH.localGroundProjection hb k))=
      HKOT23.BHH.frameSpanProjection (fun π => HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) b) := by sorry
