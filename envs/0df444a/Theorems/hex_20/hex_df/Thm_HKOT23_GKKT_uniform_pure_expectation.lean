-- Prove2me | Theorems.hex_20.hex_df.Thm_HKOT23_GKKT_uniform_pure_expectation
-- name    : HKOT23.GKKT.uniform_pure_expectation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:28.938484+00:00
-- url     : https://prove2.me/theorems/20df368f-8dba-50d2-ae1b-69921a0d45e6
-- title:
--   Born-weighted uniform measurement expectations as Haar expectations
-- statement:
--   Let $d\in\mathbb N$, let $H$ be a Haar basis in dimension $d$, and let $u\in\mathbb C^d$ be arbitrary. For every continuous $f:\mathbb C^d\to\mathbb C$,
--   $$\int f(v)\,d\operatorname{uniformLaw}(H,uu^*)(v)=d\int|\langle v,u\rangle|^2f(v)\,d\operatorname{pureHaar}(H)(v).$$
--   No unit-norm assumption on $u$ is imposed.
--
--   This expresses the measurement law as the pure Haar law weighted by its Born probability, providing the integration rule for measurement moments.
-- source:
--   Local proved source: [Solutions/HKOT23HaarBornIntegration.lean, lines 13–32](/home/krivi/internship/lean/Solutions/HKOT23HaarBornIntegration.lean:13) (source module Solutions.HKOT23HaarBornIntegration). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar uniformLaw outer)

theorem HKOT23.GKKT.uniform_pure_expectation {d : ℕ} (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    (∫ v, f v ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) =
      (d:ℝ) • (∫ v, Complex.normSq (inner ℂ (WithLp.toLp 2 v) u) • f v ∂pureHaar H) := by sorry
