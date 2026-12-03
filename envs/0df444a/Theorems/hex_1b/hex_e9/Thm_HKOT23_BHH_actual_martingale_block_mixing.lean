-- Prove2me | Theorems.hex_1b.hex_e9.Thm_HKOT23_BHH_actual_martingale_block_mixing
-- name    : HKOT23.BHH.actual_martingale_block_mixing
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:28:46.603232+00:00
-- url     : https://prove2.me/theorems/1be93072-f168-5495-bda0-d7862b1361b1
-- title:
--   Martingale block mixing for the actual local ground projectors
-- statement:
--   Let $k,n\in\mathbb N$, put $\ell=\operatorname{safeMixingWindow}(k+1)=6\lceil\log_2(2(k+1))\rceil$, and suppose $n\ge\ell-1$ and $\ell+1,n+\ell,n+\ell+1\ge2$. On consecutive chain blocks of lengths $n,\ell,1$, let $P$ be the actual suffix ground projector, $Q$ the actual prefix ground projector, and $R$ the actual whole-chain ground projector, all in the specified split tensor coordinates and with identity action on idle sites. Every vector $x$ in this split chain space satisfies
--   $$\|P((Q-R)x)\|\le\frac{1}{2\sqrt\ell}\|(Q-R)x\|.$$
--
--   This supplies the vector form of the local mixing hypothesis in the martingale gap argument.
-- source:
--   Local proved source: [Solutions/HKOT23ActualMartingaleMixing.lean, lines 34–56](/home/krivi/internship/lean/Solutions/HKOT23ActualMartingaleMixing.lean:34) (source module Solutions.HKOT23ActualMartingaleMixing). BHH16 Eq. (70), with the direct overlap estimate and enlarged safe mixing window used in this formalization; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_c7.hex_37.Def_HKOT23Verified_HKOT23ActualMartingaleMixing
import Definitions.hex_29.hex_d4.Def_HKOT23Verified_HKOT23ActualSplitMixing
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_c6.hex_ed.Def_HKOT23Verified_HKOT23SplitGroundProjections
import Definitions.hex_fb.hex_74.Def_HKOT23Verified_HKOT23SplitWordIsometry
import Definitions.hex_74.hex_ff.Def_HKOT23Verified_HKOT23TensorGroundFrameBound
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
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
import Theorems.hex_19.hex_cc.Thm_HKOT23_BHH_actual_chain_ground_eq_spanProjection
import Theorems.hex_c6.hex_63.Thm_HKOT23_BHH_actual_split_ground_mixing
import Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
import Theorems.hex_58.hex_18.Thm_HKOT23_BHH_frameSpanProjection_isStarProjection
import Theorems.hex_73.hex_b3.Thm_HKOT23_BHH_splitPrefixProjection_nested
import Theorems.hex_af.hex_2a.Thm_HKOT23_BHH_wordTensorJoin_tensorVector
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
attribute [local instance] HKOT23.BHH.martingaleSplitNorm
attribute [local instance] HKOT23.BHH.martingaleSplitInner

theorem HKOT23.BHH.actual_martingale_block_mixing (k n : ℕ)
    (hn : HKOT23.BHH.safeMixingWindow (k+1)-1 ≤ n)
    (hL : 2 ≤ HKOT23.BHH.safeMixingWindow (k+1)+1)
    (hQ : 2 ≤ n+HKOT23.BHH.safeMixingWindow (k+1))
    (hR : 2 ≤ n+(HKOT23.BHH.safeMixingWindow (k+1)+1))
    (x : HKOT23.BHH.SplitChainSpace ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2)) n (HKOT23.BHH.safeMixingWindow (k+1))) :
    ‖HKOT23.BHH.actualSplitLocalGround n (HKOT23.BHH.safeMixingWindow (k+1)) hL k
      ((HKOT23.BHH.actualSplitPrefixGround n (HKOT23.BHH.safeMixingWindow (k+1)) hQ k-
        HKOT23.BHH.actualSplitGlobalGround n (HKOT23.BHH.safeMixingWindow (k+1)) hR k) x)‖ ≤
      (1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow (k+1))))*
        ‖(HKOT23.BHH.actualSplitPrefixGround n (HKOT23.BHH.safeMixingWindow (k+1)) hQ k-
          HKOT23.BHH.actualSplitGlobalGround n (HKOT23.BHH.safeMixingWindow (k+1)) hR k) x‖ := by sorry
