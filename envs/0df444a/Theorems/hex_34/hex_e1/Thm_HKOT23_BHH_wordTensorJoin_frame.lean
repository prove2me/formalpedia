-- Prove2me | Theorems.hex_34.hex_e1.Thm_HKOT23_BHH_wordTensorJoin_frame
-- name    : HKOT23.BHH.wordTensorJoin_frame
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:00.212095+00:00
-- url     : https://prove2.me/theorems/34e1e481-d954-54c5-a628-ef21714e09fa
-- title:
--   Joining tensor-word coordinates transports frame operators exactly
-- statement:
--   Let $I,J$ be finite sets, let $v_j\in\mathbb C^I$, and let $n,m\in\mathbb N$. Let $L_{n,m}$ be the canonical isometric identification of the tensor product of the length-$n$ and length-$m$ word coefficient spaces with the length-$(n+m)$ word coefficient space. Then
--   $$L_{n,m}\left(\sum_j |v_j^{\otimes n}\rangle\langle v_j^{\otimes n}|\otimes|v_j^{\otimes m}\rangle\langle v_j^{\otimes m}|\right)L_{n,m}^{-1}=\sum_j|v_j^{\otimes(n+m)}\rangle\langle v_j^{\otimes(n+m)}|.$$
--
--   This provides the exact coordinate transport for split-block and whole-chain frame operators.
-- source:
--   Local proved source: [Solutions/HKOT23TensorFrameTransport.lean, lines 73–82](/home/krivi/internship/lean/Solutions/HKOT23TensorFrameTransport.lean:73) (source module Solutions.HKOT23TensorFrameTransport). Local tensor-coordinate transport lemma for the BHH16 chain-frame calculation; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_e4.hex_97.Def_HKOT23Verified_HKOT23TensorFrameTransport
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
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
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_af.hex_2a.Thm_HKOT23_BHH_wordTensorJoin_tensorVector
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.frameWordTensorNorm
attribute [local instance] HKOT23.BHH.frameWordTensorInner
attribute [local instance] HKOT23.BHH.frameWordTensorComplete

theorem HKOT23.BHH.wordTensorJoin_frame {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (v : J → EuclideanSpace ℂ I) (n m : ℕ) :
    (HKOT23.BHH.wordTensorJoin n m).conjStarAlgEquiv
      (∑ j,TensorProduct.mapL
        (rankOne ℂ (HKOT23.BHH.tensorVector (v j) n) (HKOT23.BHH.tensorVector (v j) n))
        (rankOne ℂ (HKOT23.BHH.tensorVector (v j) m) (HKOT23.BHH.tensorVector (v j) m)))=
      ∑ j,rankOne ℂ (HKOT23.BHH.tensorVector (v j) (n+m)) (HKOT23.BHH.tensorVector (v j) (n+m)) := by sorry
