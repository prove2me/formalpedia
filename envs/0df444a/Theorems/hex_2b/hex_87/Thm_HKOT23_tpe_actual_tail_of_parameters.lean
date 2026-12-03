-- Prove2me | Theorems.hex_2b.hex_87.Thm_HKOT23_tpe_actual_tail_of_parameters
-- name    : HKOT23.tpe_actual_tail_of_parameters
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:29:41.704163+00:00
-- url     : https://prove2.me/theorems/2b87e95d-382d-529b-be98-3e829b71fbc4
-- title:
--   An operator-norm tail bound from explicit moment and sample budgets
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, let $\mu$ be a probability law on $\mathrm U(d)$, and let $u\in\mathbb C^d$ be unit. Choose $m,N,p\in\mathbb N$ with $m,N\ge d+1$, $0<p\le N$, and $m\ge145920N$. Let $\delta,r>0$ and $\lambda\in\mathbb R$ satisfy
--   $$\log(4d/\delta)\le p\log16,\qquad\frac{145920N}{m}\le\frac{r^2}{16},\qquad\lambda\le\frac{(\delta/2)r^{2p}}{(d+1+md^2)^{2p}m\sqrt d}.$$
--   Assume $\|M_s(\mu)-M_s(\mathrm{haarReferenceLaw}(H))\|_{\rm op}\le\lambda$ for every integer $0\le s\le2p$, where $M_s$ is the averaged $(s+1)$-copy paired unitary moment operator. For the linear estimator $L=\frac{d+1}{m}\sum_tV_te_{J_t}e_{J_t}^*V_t^*-I_d$ from $m$ independent basis-and-Born-outcome pairs with basis law $\mu$,
--   $$\Pr\{\|uu^*-L\|_{\rm op}>r\}\le\delta.$$
--
--   This turns the even trace-moment transfer into the explicit failure budget needed for reconstruction.
-- source:
--   Local Lean source: `Solutions/HKOT23TPEFailureBudget.lean`, lines 10–42 (module `Solutions.HKOT23TPEFailureBudget`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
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
import Theorems.hex_e4.hex_b6.Thm_HKOT23_tpe_actual_operator_tail
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.tpe_actual_tail_of_parameters {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : d+1 ≤ m) (hN : d+1 ≤ N) (hp : p ≤ N) (hp0 : 0 < p)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ))
    (delta r : ℝ) (hdelta : 0 < delta) (hr : 0 < r)
    (hlog : Real.log (4*(d:ℝ)/delta) ≤ (p:ℝ)*Real.log 16)
    (hscale : 145920*(N:ℝ)/(m:ℝ) ≤ r^2/16) (lam : ℝ)
    (hlam : lam ≤ ((delta/2)*r^(2*p))/
      (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d))
    (hTPE : ∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) :
    (HKOT23.measuredBatchLaw m μ u).real
      {x | r < ‖Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)‖} ≤ delta := by sorry
