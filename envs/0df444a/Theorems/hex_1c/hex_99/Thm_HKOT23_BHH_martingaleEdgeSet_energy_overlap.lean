-- Prove2me | Theorems.hex_1c.hex_99.Thm_HKOT23_BHH_martingaleEdgeSet_energy_overlap
-- name    : HKOT23.BHH.martingaleEdgeSet_energy_overlap
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:34.458421+00:00
-- url     : https://prove2.me/theorems/1c990323-d328-5951-9d1d-7113530eea0f
-- title:
--   The total local-window energy counts each interaction at most twice the width
-- statement:
--   Let $N,\ell\in\mathbb N$, and let $f:\{0,\ldots,N-1\}\to\mathbb R$ satisfy $f(j)\ge0$. Define $T_i=\{j<N:j<i+1\}$ for $i<2\ell$, and $T_i=\{j<N:j\le i<j+\ell\}$ otherwise. Then
--   $$\sum_{i<N}\sum_{j\in T_i}f(j)\le2\ell\sum_{j<N}f(j).$$
--
--   This bounds the overlap cost of all boundary-adapted local energy comparisons in the ambient chain criterion.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientChainWindows.lean, theorem at line 44](/home/krivi/internship/lean/Solutions/HKOT23AmbientChainWindows.lean:44) (source module Solutions.HKOT23AmbientChainWindows). Local boundary-adapted ambient-chain construction for the Nachtergaele martingale method, with doubled overlap width. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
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
import Theorems.hex_61.hex_39.Thm_HKOT23_BHH_backwardWindow_overlap
import Theorems.hex_6f.hex_f9.Thm_HKOT23_BHH_bounded_window_sum
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.martingaleEdgeSet_energy_overlap (N ell : ℕ) (f : Fin N → ℝ)
    (hf : ∀ j,0 ≤ f j) :
    (∑ i,∑ j ∈ HKOT23.BHH.martingaleEdgeSet N ell i,f j) ≤ (2*ell:ℕ)*(∑ j,f j) := by sorry
