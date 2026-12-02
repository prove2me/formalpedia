-- Prove2me | Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
-- name    : HKOT23.BHH.permutationVector_inner
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:25.2449+00:00
-- url     : https://prove2.me/theorems/058ed06f-62fa-594e-bc39-14befcaf5eb3
-- title:
--   Inner products of normalized vectorized permutation operators
-- statement:
--   Let $d\ge1$, let $r\in\mathbb N$, and let $\sigma,\pi\in S_r$. Write $P_\tau$ for the tensor-factor permutation operator and $v_\tau=d^{-r/2}\operatorname{vec}(P_\tau)$ for its normalized vectorization. Then
--   $$\langle v_\sigma,v_\pi\rangle=d^{-r}\operatorname{tr}(P_\pi P_\sigma^{\mathsf T}).$$
--
--   This converts permutation-vector Gram entries into permutation traces.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHGramRows.lean`, lines 30–50 (module `Solutions.HKOT23BHHGramRows`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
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
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)

theorem HKOT23.BHH.permutationVector_inner {d : ℕ} (hd : 0 < d) (r : ℕ) (σ π : Equiv.Perm (Fin r)) :
    inner ℂ (HKOT23.BHH.permutationVector d r σ) (HKOT23.BHH.permutationVector d r π)=
      (1/(d:ℝ)^r) • Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose) := by sorry
