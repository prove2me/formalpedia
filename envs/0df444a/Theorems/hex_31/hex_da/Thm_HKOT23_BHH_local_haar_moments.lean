-- Prove2me | Theorems.hex_31.hex_da.Thm_HKOT23_BHH_local_haar_moments
-- name    : HKOT23.BHH.local_haar_moments
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:13:00.998173+00:00
-- url     : https://prove2.me/theorems/31da69a2-2e4f-53fd-ad60-063b9a4af768
-- title:
--   Exact Haar pure-state tensor moments
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis in dimension $d$, and let $r\in\mathbb N$. For a Haar-distributed unit vector $v$, write $\rho_v=vv^*$, and let $P_\pi$ be the tensor-factor permutation matrix associated to $\pi\in S_r$. Every entry of $\rho_v^{\otimes r}$ is integrable under $\operatorname{pureHaar}(H)$, and
--   $$\int\rho_v^{\otimes r}\,d\operatorname{pureHaar}(H)(v)=\frac{\sum_{\pi\in S_r}P_\pi}{\prod_{j=0}^{r-1}(d+j)}.$$
--
--   This supplies the normalized symmetric-tensor Haar moment identity used in the permutation Gram estimates.
-- source:
--   Local proved source: [Solutions/HKOT23LocalHaarMoments.lean, lines 10–17](/home/krivi/internship/lean/Solutions/HKOT23LocalHaarMoments.lean:10) (source module Solutions.HKOT23LocalHaarMoments). Schur–Weyl symmetric-projector Haar moment identity, as used in BHH16 and the GKKT20 Haar moment analysis; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_53.hex_f7.Thm_HKOT23_BHH_pureHaar_moments_of_unitary_commutant_span
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem HKOT23.BHH.local_haar_moments {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
    (∀ i j,Integrable (fun v => tensorPower (outer v) r i j) (pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v,tensorPower (outer v) r i j ∂pureHaar H)=
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),permutationOp d r π := by sorry
