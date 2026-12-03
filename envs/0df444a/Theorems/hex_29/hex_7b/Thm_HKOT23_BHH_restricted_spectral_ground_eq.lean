-- Prove2me | Theorems.hex_29.hex_7b.Thm_HKOT23_BHH_restricted_spectral_ground_eq
-- name    : HKOT23.BHH.restricted_spectral_ground_eq
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:55.030778+00:00
-- url     : https://prove2.me/theorems/297b6c25-9777-5b41-bd61-3cc18bc776ea
-- title:
--   The restricted spectral ground projector equals the ambient common-ground projector
-- statement:
--   Let $b\ge2$, $k\in\mathbb N$, and $s\subseteq\{0,\ldots,b-2\}$. Let $H_s=\operatorname{restrictedMomentHamiltonian}(b,k,s)$ act in the original full-chain moment coordinates. Let $\operatorname{supp}(H_s)$ be its spectral-support projection, and let $\mathcal C$ convert a matrix into its continuous Euclidean operator. With $P_e=\operatorname{placedHaarMoment}(b,e,k)$,
--   $$\mathcal C(I-\operatorname{supp}(H_s))=\operatorname{edgeGroundProjection}(P,s).$$
--
--   Thus the actual spectral ground projector of each restricted Hamiltonian is exactly the common fixed-space projection used in the ambient chain model.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientMomentHamiltonian.lean, theorem at line 46](/home/krivi/internship/lean/Solutions/HKOT23AmbientMomentHamiltonian.lean:46) (source module Solutions.HKOT23AmbientMomentHamiltonian). Local identification of actual restricted BHH moment Hamiltonians with common fixed-space projections in one original ambient chain space. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
import Definitions.hex_76.hex_48.Def_HKOT23Verified_HKOT23AmbientMomentHamiltonian
import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_0e.hex_de.Def_HKOT23Verified_HKOT23BHHGroundSpaceIntersection
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_c0.hex_62.Thm_HKOT23_BHH_positive_sum_kernel_iff
import Theorems.hex_5b.hex_44.Thm_HKOT23_BHH_spectralComplement_range
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.restricted_spectral_ground_eq {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : Finset (Fin (b-1))) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (1-HKOT23.BHH.spectralSupport (HKOT23.BHH.restrictedMomentHamiltonian hb k s)
        (HKOT23.BHH.restrictedMomentHamiltonian_posSemidef hb k s).isHermitian)=
      HKOT23.BHH.edgeGroundProjection (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) s := by sorry
