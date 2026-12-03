-- Prove2me | Theorems.hex_04.hex_ef.Thm_HKOT23_GKKT_uniform_even_trace_moment
-- name    : HKOT23.GKKT.uniform_even_trace_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:23:33.628071+00:00
-- url     : https://prove2.me/theorems/04efad95-00b9-5211-9fc0-27d4d592eeb4
-- title:
--   Even trace moments of the uniform pure-state estimator
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, and let $u\in\mathbb C^d$ be unit with $\rho=uu^*$. Let $m,N,p\in\mathbb N$ satisfy $m>0$, $N\ge d+1$, $p\le N$, and $m\ge145920N$. Draw $v_1,\ldots,v_m$ independently from $\mathrm{uniformLaw}(H,\rho)$ and set $L=\frac{d+1}{m}\sum_t v_tv_t^*-I_d$. Then
--   $$0\le\mathbb E\operatorname{Re}\operatorname{tr}\bigl((L-\rho)^{2p}\bigr)\le2d\left(\frac{145920N}{m}\right)^p.$$
--
--   This gives the Haar-reference trace-moment estimate used in the transfer to approximate moment ensembles.
-- source:
--   Local Lean source: `Solutions/HKOT23UniformTraceMoments.lean`, lines 32–68 (module `Solutions.HKOT23UniformTraceMoments`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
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
import Theorems.hex_07.hex_a9.Thm_HKOT23_GKKT_concentration_trace_moment_ae
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_ab.hex_a9.Thm_HKOT23_GKKT_uniform_operator_bernstein_envelope
import Theorems.hex_ca.hex_bc.Thm_HKOT23_GKKT_uniform_prelim_error_bound_ae
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_83.hex_6e.Thm_HKOT23_GKKT_uniform_scalar_mean_zero
import Theorems.hex_75.hex_23.Thm_HKOT23_GKKT_uniform_scalar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim uniformLaw HaarBasis)

theorem HKOT23.GKKT.uniform_even_trace_moment {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : 0 < m) (hN : d+1 ≤ N) (hp : p ≤ N)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ)) :
    0 ≤ (∫ x, (Matrix.trace ((prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p))).re
      ∂Measure.pi (fun _ : Fin m => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))) ∧
    (∫ x, (Matrix.trace ((prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p))).re
      ∂Measure.pi (fun _ : Fin m => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))) ≤
        2*(d:ℝ)*(145920*(N:ℝ)/(m:ℝ))^p := by sorry
