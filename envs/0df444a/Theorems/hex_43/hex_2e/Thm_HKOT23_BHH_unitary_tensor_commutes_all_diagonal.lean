-- Prove2me | Theorems.hex_43.hex_2e.Thm_HKOT23_BHH_unitary_tensor_commutes_all_diagonal
-- name    : HKOT23.BHH.unitary_tensor_commutes_all_diagonal
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:50.662278+00:00
-- url     : https://prove2.me/theorems/432e4a5f-c87b-5f2e-a958-d83befb0cc5b
-- title:
--   Commutation with all unitary tensor powers implies diagonal commutation
-- statement:
--   Let $d,r\in\mathbb N$ and let $T$ be a complex matrix acting on the length-$r$ word space over $d$ symbols. Suppose
--   $$U^{\otimes r}T=TU^{\otimes r}\qquad(U\in\mathrm U(d)).$$
--   For every diagonal entry function $z:\{0,\ldots,d-1\}\to\mathbb C$, one then has
--   $$\operatorname{diag}(z)^{\otimes r}T=T\operatorname{diag}(z)^{\otimes r}.$$
--
--   This extends a unitary commutant condition to arbitrary complex diagonal matrices for the Schur–Weyl argument.
-- source:
--   Local proved source: [Solutions/HKOT23UnitaryTensorDiagonalExtension.lean, lines 40–70](/home/krivi/internship/lean/Solutions/HKOT23UnitaryTensorDiagonalExtension.lean:40) (source module Solutions.HKOT23UnitaryTensorDiagonalExtension). Local finite-dimensional Schur–Weyl/commutant derivation for BHH16 Lemma 17; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem HKOT23.BHH.unitary_tensor_commutes_all_diagonal {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,tensorPower U.val r*T=T*tensorPower U.val r)
    (z : Fin d → ℂ) :
    tensorPower (Matrix.diagonal z) r*T=T*tensorPower (Matrix.diagonal z) r := by sorry
