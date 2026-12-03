-- Prove2me | Theorems.hex_0a.hex_c5.Thm_HKOT23_BHH_canonical_permutation_chain_frame_projection_bound
-- name    : HKOT23.BHH.canonical_permutation_chain_frame_projection_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:57.374973+00:00
-- url     : https://prove2.me/theorems/0ac5ed07-6106-52d5-a1c1-d0d4e84715db
-- title:
--   Canonical permutation chain frame approximates its span projection
-- statement:
--   Let $d\ge1$ and $r,n\in\mathbb N$ satisfy $r^2\le d^n$. Let $F_{d,r,n}$ be the frame operator formed from the $n$-fold tensor powers of normalized permutation vectors and let $P_{d,r,n}$ be the orthogonal projection onto their span. Then
--   $$\|F_{d,r,n}-P_{d,r,n}\|_{\rm op}\le\frac{r^2}{d^n}.$$
--
--   This is the canonical, Haar-basis-independent chain frame approximation used in the ground-space comparison.
-- source:
--   Local Lean source: `Solutions/HKOT23CanonicalHaarBasis.lean`, lines 48–53 (module `Solutions.HKOT23CanonicalHaarBasis`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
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
import Theorems.hex_82.hex_7e.Thm_HKOT23_BHH_frame_operator_support_bound
import Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.canonical_permutation_chain_frame_projection_bound {d : ℕ} (hd : 0 < d)
    (r n : ℕ) (hr : (r:ℝ)^2 ≤ (d:ℝ)^n) :
    ‖HKOT23.BHH.permutationChainFrame d r n-HKOT23.BHH.permutationChainSpanProjection d r n‖ ≤
      (r:ℝ)^2/(d:ℝ)^n := by sorry
