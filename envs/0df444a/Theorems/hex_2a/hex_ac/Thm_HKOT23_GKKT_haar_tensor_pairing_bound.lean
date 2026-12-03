-- Prove2me | Theorems.hex_2a.hex_ac.Thm_HKOT23_GKKT_haar_tensor_pairing_bound
-- name    : HKOT23.GKKT.haar_tensor_pairing_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:08.070802+00:00
-- url     : https://prove2.me/theorems/2aac30af-a10e-5bc1-89f4-e7edfcf44989
-- title:
--   A Haar tensor pairing bound for a positive trace-bounded test matrix
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law, and let $\rho,B\in\mathbb C^{d\times d}$ be positive semidefinite with $\operatorname{tr}\rho=1$ and $\operatorname{Re}\operatorname{tr}B\le3$. For every $p\in\mathbb N$,
--   $$\left|\int\operatorname{tr}(vv^*\rho)\bigl(\operatorname{tr}(vv^*B)\bigr)^p\,d\mathrm{pureHaar}(H)(v)\right|\le\frac{3^p}{\binom{d+p}{p+1}}.$$
--
--   This bounds the positive tensor pairings needed for the Born-weighted scalar moment estimates.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarTensorPairing.lean`, lines 52–72 (module `Solutions.HKOT23HaarTensorPairing`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_23.hex_d8.Def_HKOT23Verified_Def_HKOT23_TensorHeadTail
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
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
import Theorems.hex_cc.hex_ce.Thm_HKOT23_GKKT_symmetric_average_norm_le_one
import Theorems.hex_53.hex_99.Thm_HKOT23_GKKT_tensorPower_posSemidef
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer tensorPower pureHaar HaarBasis permutationOp)

theorem HKOT23.GKKT.haar_tensor_pairing_bound {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (rho B : Matrix (Fin d) (Fin d) ℂ) (hrho : rho.PosSemidef) (hB : B.PosSemidef)
    (hrhoTrace : rho.trace=1) (hBTrace : B.trace.re ≤ 3) (p : ℕ) :
    ‖∫ v, Matrix.trace (outer v*rho)*(Matrix.trace (outer v*B))^p ∂pureHaar H‖ ≤
      (1/((d+p).choose (p+1):ℝ))*(3:ℝ)^p := by sorry
