-- Prove2me | Theorems.hex_42.hex_83.Thm_HKOT23_tpe_actual_even_trace_moment
-- name    : HKOT23.tpe_actual_even_trace_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:25:56.842155+00:00
-- url     : https://prove2.me/theorems/4283c4d2-13f5-5a00-abc9-39b549010203
-- title:
--   Even trace moment bound for an approximately Haar measured experiment
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, let $\mu$ be a probability law on $\mathrm U(d)$, and let $u\in\mathbb C^d$ be unit with $\rho=uu^*$. Let $m,N,p\in\mathbb N$ satisfy $m,N\ge d+1$, $0<p\le N$, and $m\ge145920N$. Let $\lambda\in\mathbb R$ and suppose
--   $$\|M_s(\mu)-M_s(\mathrm{haarReferenceLaw}(H))\|_{\rm op}\le\lambda\quad(0\le s\le2p),$$
--   where $M_s$ is the averaged $(s+1)$-copy paired unitary moment operator. For $m$ independent measured pairs with basis law $\mu$ and conditional Born outcomes, let $L=\frac{d+1}{m}\sum_tV_te_{J_t}e_{J_t}^*V_t^*-I_d$. Then
--   $$\mathbb E\operatorname{Re}\operatorname{tr}\bigl((\rho-L)^{2p}\bigr)\le2d\left(\frac{145920N}{m}\right)^p+(d+1+md^2)^{2p}m\sqrt d\,\lambda.$$
--
--   This combines the Haar-reference even-moment bound with the actual-experiment moment replacement error.
-- source:
--   Local Lean source: `Solutions/HKOT23TPEActualTraceBound.lean`, lines 13–49 (module `Solutions.HKOT23TPEActualTraceBound`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_84.hex_14.Def_HKOT23Verified_Def_HKOT23_TraceExpansion
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_04.hex_ef.Thm_HKOT23_GKKT_uniform_even_trace_moment
import Theorems.hex_16.hex_19.Thm_HKOT23_actual_trace_moment_expansion
import Theorems.hex_65.hex_5e.Thm_HKOT23_fixed_word_trace_norm_le_one
import Theorems.hex_e1.hex_7d.Thm_HKOT23_haar_reference_even_trace_moment_eq
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_c1.hex_44.Thm_HKOT23_measuredPair_column_moment
import Theorems.hex_41.hex_9a.Thm_HKOT23_monomial_sum_replacement
import Theorems.hex_86.hex_47.Thm_HKOT23_tpe_born_contraction
import Theorems.hex_77.hex_2b.Thm_HKOT23_tpe_born_integrand
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.tpe_actual_even_trace_moment {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : d+1 ≤ m) (hN : d+1 ≤ N) (hp : p ≤ N) (hp0 : 0 < p)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ)) (lam : ℝ)
    (hTPE : ∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) :
    (∫ x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
      (Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^(2*p))).re
        ∂HKOT23.measuredBatchLaw m μ u) ≤
      2*(d:ℝ)*(145920*(N:ℝ)/(m:ℝ))^p+
        ((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*(Real.sqrt d*lam) := by sorry
