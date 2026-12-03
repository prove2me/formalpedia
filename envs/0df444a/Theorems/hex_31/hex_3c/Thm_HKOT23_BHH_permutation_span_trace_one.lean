-- Prove2me | Theorems.hex_31.hex_3c.Thm_HKOT23_BHH_permutation_span_trace_one
-- name    : HKOT23.BHH.permutation_span_trace_one
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:02.962391+00:00
-- url     : https://prove2.me/theorems/313ceccd-e530-5413-b1e2-622001f07aba
-- title:
--   Trace-one invariant element of the permutation span
-- statement:
--   Let $d\ge1$, $r\in\mathbb N$, and let $M$ act on $(\mathbb C^d)^{\otimes r}$. Suppose $M$ lies in the span of the tensor permutations, is left fixed by every $P_\pi$, and satisfies $\operatorname{tr}M=1$. Then
--   $$M=\frac{1}{\prod_{j=0}^{r-1}(d+j)}\sum_{\pi\in S_r}P_\pi.$$
--
--   This supplies the exact normalization of a permutation-invariant Haar moment after its span membership has been proved.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarSymmetricNormalizer.lean`, lines 11–34 (module `Solutions.HKOT23HaarSymmetricNormalizer`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_07.hex_ea.Def_HKOT23Verified_HKOT23PermutationCommutant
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_2e.hex_de.Thm_HKOT23_BHH_left_fixed_group_span_scalar_sum
import Theorems.hex_e5.hex_f0.Thm_HKOT23_PermutationTrace_trace_permutation_sum_local
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem HKOT23.BHH.permutation_span_trace_one {d : ℕ} (hd : 0 < d) (r : ℕ)
    (M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hspan : M ∈ Submodule.span ℂ (Set.range (permutationOp d r)))
    (hfix : ∀ π : Equiv.Perm (Fin r),permutationOp d r π*M=M)
    (htrace : M.trace=1) :
    M=(1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),permutationOp d r π := by sorry
