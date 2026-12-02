-- Prove2me | Theorems.hex_48.hex_1f.Thm_HKOT23_BHH_tensor_frame_product_expansion
-- name    : HKOT23.BHH.tensor_frame_product_expansion
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:24.556915+00:00
-- url     : https://prove2.me/theorems/481fe920-8a2e-5371-adb7-0255a0f6e0dc
-- title:
--   Exact expansion of a three-factor tensor frame product
-- statement:
--   Let $E,F,G$ be complex inner product spaces, let $J$ be finite, and let $A_i,B_i,C_i$ be continuous endomorphisms of $E,F,G$, respectively. Assume only $C_i^2=C_i$ for each $i$. Then
--   $$\left(\sum_j I\otimes B_j\otimes C_j\right)\left(\sum_i A_i\otimes B_i\otimes I-\sum_i A_i\otimes B_i\otimes C_i\right)=\sum_i A_i\otimes\sum_{j\ne i}(B_jB_i)\otimes\bigl(C_j(I-C_i)\bigr).$$
--
--   All tensor products use the common association $E\otimes(F\otimes G)$. This algebraic identity isolates the off-diagonal overlap residual terms in the BHH frame product.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHTensorFrameProduct.lean`, lines 37–72 (module `Solutions.HKOT23BHHTensorFrameProduct`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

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
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.tensor_frame_product_expansion {E F G J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [Fintype J] [DecidableEq J]
    (A : J → E →L[ℂ] E) (B : J → F →L[ℂ] F) (C : J → G →L[ℂ] G)
    (hC : ∀ i,C i*C i=C i) :
    (∑ j,TensorProduct.mapL (1:E →L[ℂ] E) (TensorProduct.mapL (B j) (C j)))*
      ((∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (1:G →L[ℂ] G)))-
        (∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (C i))))=
      ∑ i,TensorProduct.mapL (A i)
        (∑ j ∈ Finset.univ.erase i,TensorProduct.mapL (B j*B i) (C j*(1-C i))) := by sorry
