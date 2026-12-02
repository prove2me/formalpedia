-- Prove2me | Theorems.hex_34.hex_01.Thm_HKOT23_BHH_projection_mul_of_fixes_frame
-- name    : HKOT23.BHH.projection_mul_of_fixes_frame
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:28.300166+00:00
-- url     : https://prove2.me/theorems/34016c43-4b97-53fc-8fd7-dcf2168db3f0
-- title:
--   An operator fixing a frame fixes its entire span projection
-- statement:
--   Let $E$ be a finite-dimensional complex inner product space, let $(v_j)_{j\in J}$ be any family, and let $Q:E\to E$ be continuous and linear. If $Qv_j=v_j$ for every $j$, then
--   $$QP=P,$$
--   where $P$ is the orthogonal projection onto $\operatorname{span}_{\mathbb C}\{v_j:j\in J\}$. The operator $Q$ need not itself be a projection. This proves nesting identities from their action on generating vectors.
-- source:
--   Local Lean source: `Solutions/HKOT23FrameSpanTensor.lean`, lines 9–23 (module `Solutions.HKOT23FrameSpanTensor`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.projection_mul_of_fixes_frame {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : J → E) (Q : E →L[ℂ] E) (h : ∀ j,Q (v j)=v j) :
    Q*HKOT23.BHH.frameSpanProjection v=HKOT23.BHH.frameSpanProjection v := by sorry
