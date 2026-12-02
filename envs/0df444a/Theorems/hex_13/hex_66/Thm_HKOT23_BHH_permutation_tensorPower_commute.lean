-- Prove2me | Theorems.hex_13.hex_66.Thm_HKOT23_BHH_permutation_tensorPower_commute
-- name    : HKOT23.BHH.permutation_tensorPower_commute
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:06.785297+00:00
-- url     : https://prove2.me/theorems/1366cbf3-31ec-5fe2-b814-be8ede2568ad
-- title:
--   Tensor permutations commute with identical matrix tensor powers
-- statement:
--   For all $d,r\in\mathbb N$, all $A\in\mathbb C^{d\times d}$, and all $\pi\in S_r$,
--   $$P_\pi A^{\otimes r}=A^{\otimes r}P_\pi,$$
--   where $P_\pi$ permutes the $r$ tensor factors. No unitarity hypothesis on $A$ is required. This is the basic inclusion of the permutation span in the tensor-power commutant.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHGroundSpaceCommutant.lean`, lines 10–28 (module `Solutions.HKOT23BHHGroundSpaceCommutant`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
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
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem HKOT23.BHH.permutation_tensorPower_commute {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (r : ℕ) (π : Equiv.Perm (Fin r)) :
    permutationOp d r π*tensorPower A r=tensorPower A r*permutationOp d r π := by sorry
