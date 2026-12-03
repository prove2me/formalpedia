-- Prove2me | Theorems.hex_16.hex_19.Thm_HKOT23_actual_trace_moment_expansion
-- name    : HKOT23.actual_trace_moment_expansion
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:45.393659+00:00
-- url     : https://prove2.me/theorems/1619f99c-deb5-54f6-9fa3-b80647c8e7e9
-- title:
--   Exact trace-moment expansion under the actual measured-batch law
-- statement:
--   Let $d\ge1$, let $m,k\in\mathbb N$, let $\mu$ be a probability law on $\mathrm U(d)$, and let $u\in\mathbb C^d$ be unit with $\rho=uu^*$. Draw $m$ independent measured pairs $(V_t,J_t)$, where $V_t\sim\mu$ and $J_t=j$ has conditional Born weight $|(V_t^*u)_j|^2$. Put $L=\frac{d+1}{m}\sum_tV_te_{J_t}e_{J_t}^*V_t^*-I_d$, using the formal zero-division convention if $m=0$. Let $\mathcal E$ consist of the $d$ diagonal identity terms, one $\rho$ term, and $md^2$ column-entry terms. Associate $A_e=E_{aa}$, $\rho$, or $E_{ab}$ to these cases, and scales $s_e=1$, $1$, or $-(d+1)/m$, respectively. For an ordered word $w\in\mathcal E^k$, set $c_w=(\prod_qs_{w_q})\operatorname{tr}(A_{w_0}\cdots A_{w_{k-1}})$. Let $a_{w,t},b_{w,t}$ list its column-entry row and column indices belonging to trial $t$, and let $B_\mu(u;a,b)$ be the averaged Born-weighted column monomial, defined by $B_\mu(u;a,b)=\int\sum_j|(V^*u)_j|^2\prod_qV_{a_qj}\overline{V_{b_qj}}\,d\mu(V)$. Then
--   $$\mathbb E\operatorname{tr}\bigl((\rho-L)^k\bigr)=\sum_{w\in\mathcal E^k}c_w\prod_{t=0}^{m-1}B_\mu(u;a_{w,t},b_{w,t}).$$
--
--   This is the actual-law form of Appendix C's ordered trace expansion and independent trial factorization.
-- source:
--   Local Lean source: `Solutions/HKOT23ActualTraceMoments.lean`, lines 32–78 (module `Solutions.HKOT23ActualTraceMoments`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_84.hex_14.Def_HKOT23Verified_Def_HKOT23_TraceExpansion
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_c1.hex_44.Thm_HKOT23_measuredPair_column_moment
import Theorems.hex_67.hex_69.Thm_HKOT23_ordered_sum_power
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.actual_trace_moment_expansion {d m : ℕ} (hd : 0 < d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (k : ℕ) :
    (∫ z : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
      Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (z t).1.val) (fun t => (z t).2))^k) ∂HKOT23.measuredBatchLaw m μ u) =
      ∑ w : Fin k → HKOT23.ErrorTerm d m, HKOT23.errorWordCoefficient u w * ∏ t : Fin m,
        averagedBornMoment μ u (HKOT23.wordTrialRows hd w t) (HKOT23.wordTrialCols hd w t) := by sorry
