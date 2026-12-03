-- Prove2me | Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
-- name    : HKOT23.BHH.permutation_gram_operator_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:57.171758+00:00
-- url     : https://prove2.me/theorems/14619106-1365-50d7-9c88-63dbf1e91199
-- title:
--   Operator norm bound for the normalized permutation Gram matrix
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law in dimension $d$, and let $r\in\mathbb N$ satisfy $r^2\le d$. Let $\Gamma_{d,r}$ have entries $\langle v_\sigma,v_\pi\rangle$ for the normalized vectorized tensor permutations $v_\pi=d^{-r/2}\operatorname{vec}(P_\pi)$. Then
--   $$\|\Gamma_{d,r}-I\|_{\rm op}\le\frac{r^2}{d}.$$
--
--   The Haar basis is an explicit hypothesis of this supporting result. The estimate promotes the permutation Gram row bound to an operator norm bound.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHGramOperator.lean`, lines 22–49 (module `Solutions.HKOT23BHHGramOperator`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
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
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_24.hex_8a.Thm_HKOT23_BHH_hermitian_operatorNorm_le_row_sum
import Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
import Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
import Theorems.hex_27.hex_90.Thm_HKOT23_BHH_rising_factorial_ratio_bound
import Theorems.hex_e5.hex_f0.Thm_HKOT23_PermutationTrace_trace_permutation_sum_local
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)

theorem HKOT23.BHH.permutation_gram_operator_bound {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (hr : (r:ℝ)^2 ≤ d) :
    ‖HKOT23.BHH.permutationGramMatrix d r-1‖ ≤ (r:ℝ)^2/d := by sorry
