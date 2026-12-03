-- Prove2me | Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
-- name    : HKOT23.GKKT.integrable_uniformLaw_continuous
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:30.620539+00:00
-- url     : https://prove2.me/theorems/3356f3fb-6978-5f49-8a1c-a488160207de
-- title:
--   Continuous functions are integrable under the uniform measurement law
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis in dimension $d$, and let $u\in\mathbb C^d$ be arbitrary. If $g:\mathbb C^d\to\mathbb R$ is continuous, then
--   $$g\in L^1\!\left(\operatorname{uniformLaw}(H,uu^*)\right).$$
--   Here $\operatorname{uniformLaw}$ is the formalized Born-weighted uniform measurement law on vector coordinates; no normalization of $u$ is assumed.
--
--   This provides integrability of continuous scalar observables used in the Haar measurement analysis.
-- source:
--   Local proved source: [Solutions/HKOT23UniformIntegrability.lean, lines 14–37](/home/krivi/internship/lean/Solutions/HKOT23UniformIntegrability.lean:14) (source module Solutions.HKOT23UniformIntegrability). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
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
open scoped MatrixOrder ComplexOrder
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem HKOT23.GKKT.integrable_uniformLaw_continuous {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) {g : (Fin d → ℂ) → ℝ} (hg : Continuous g) :
    Integrable g (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by sorry
