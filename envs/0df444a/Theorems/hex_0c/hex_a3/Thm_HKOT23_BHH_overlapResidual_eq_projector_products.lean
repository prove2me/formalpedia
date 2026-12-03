-- Prove2me | Theorems.hex_0c.hex_a3.Thm_HKOT23_BHH_overlapResidual_eq_projector_products
-- name    : HKOT23.BHH.overlapResidual_eq_projector_products
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:41.404548+00:00
-- url     : https://prove2.me/theorems/0ca366dd-e96d-5d95-80ac-758018887d57
-- title:
--   The overlap residual equals a sum of rank-one operator products
-- statement:
--   Let $I,J$ be finite sets, $v_j\in\mathbb C^I$, $\ell\in\mathbb N$, and $i\in J$. Put $w_j=v_j^{\otimes\ell}$, $A_j=|w_j\rangle\langle w_j|$, and $B_j=|v_j\rangle\langle v_j|$. The formally defined overlap residual satisfies
--   $$\operatorname{overlapResidual}(v,\ell,i)=\sum_{j\ne i}(A_jA_i)\otimes\bigl(B_j(I-B_i)\bigr).$$
--   Tensor products here are tensor products of continuous linear maps. The identity holds without assuming the $v_j$ are normalized.
--
--   This identifies the coefficient expansion with the actual product expression in the overlap calculation.
-- source:
--   Local proved source: [Solutions/HKOT23BHHOverlapResidual.lean, lines 41–65](/home/krivi/internship/lean/Solutions/HKOT23BHHOverlapResidual.lean:41) (source module Solutions.HKOT23BHHOverlapResidual). BHH16 Eq. (74), with the rank-one product order checked in the local formalization; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
open InnerProductSpace

theorem HKOT23.BHH.overlapResidual_eq_projector_products {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) (ell : ℕ) (i : J) :
    HKOT23.BHH.overlapResidual v ell i=
      ∑ j ∈ Finset.univ.erase i,TensorProduct.mapL
        (rankOne ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v j) ell)*
          rankOne ℂ (HKOT23.BHH.tensorVector (v i) ell) (HKOT23.BHH.tensorVector (v i) ell))
        (rankOne ℂ (v j) (v j)*(1-rankOne ℂ (v i) (v i))) := by sorry
