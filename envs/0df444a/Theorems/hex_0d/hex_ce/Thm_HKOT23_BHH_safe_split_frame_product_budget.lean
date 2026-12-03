-- Prove2me | Theorems.hex_0d.hex_ce.Thm_HKOT23_BHH_safe_split_frame_product_budget
-- name    : HKOT23.BHH.safe_split_frame_product_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:10:32.069742+00:00
-- url     : https://prove2.me/theorems/0dce65c7-c443-51d7-adc6-cfcd609d10d3
-- title:
--   Safe-window budget for the split permutation frame product
-- statement:
--   Let $r\ge1$, put $\ell=6\,\operatorname{clog}_2(2r)$, and let $n\in\mathbb N$ satisfy $n\ge\ell-1$. Use normalized permutation vectors $v_\pi$ in local dimension $2$. On the three tensor blocks of lengths $n,\ell,1$, let $X_{\rm loc}$ be the frame on the last $\ell+1$ factors, $X_{\rm pre}$ the frame on the first $n+\ell$ factors, and $X_{\rm all}$ the frame on all factors, with identities on the unused block. Then
--   $$\|X_{\rm loc}(X_{\rm pre}-X_{\rm all})\|_{\rm op}+\frac{5r^2}{2^\ell}\le\frac{1}{2\sqrt\ell}.$$
--
--   This is the complete replacement-frame error budget used to meet the martingale mixing threshold.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHSplitFrameMixing.lean`, lines 97–123 (module `Solutions.HKOT23BHHSplitFrameMixing`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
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
import Theorems.hex_fb.hex_a5.Thm_HKOT23_BHH_permutation_split_frame_product_norm
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_ef.hex_d8.Thm_HKOT23_BHH_safeMixingWindow_frame_factor
import Theorems.hex_b1.hex_d9.Thm_HKOT23_BHH_safe_window_mixing_threshold
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete

theorem HKOT23.BHH.safe_split_frame_product_budget {r : ℕ} (hr : 0 < r)
    (n : ℕ) (hn : HKOT23.BHH.safeMixingWindow r-1 ≤ n) :
    ‖HKOT23.BHH.splitLocalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)*
      (HKOT23.BHH.splitPrefixFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)-
        HKOT23.BHH.splitGlobalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r))‖+
      5*(r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r ≤
        1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by sorry
