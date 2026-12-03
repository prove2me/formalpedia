-- Prove2me | Theorems.hex_1d.hex_1d.Thm_HKOT23_BHH_ambientWindowGround_boundary
-- name    : HKOT23.BHH.ambientWindowGround_boundary
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:16.099412+00:00
-- url     : https://prove2.me/theorems/1d1d6813-5036-5b5a-be08-ddeb84f9a783
-- title:
--   Boundary-window ground projections annihilate the corresponding martingale differences
-- statement:
--   Let $N,\ell\in\mathbb N$, let $E$ be a finite-dimensional complex inner-product space, and let $P_j:E\to E$ be bounded complex-linear operators for $j<N$. Let $G_n$ project onto the common fixed space of edges $j<n$, and put $D_i=G_i-G_{i+1}$. If $i<N$ and $i<2\ell$, the boundary-adapted window ground projection $Q_i=\operatorname{ambientWindowGround}(P,\ell,i)$ uses the whole prefix through edge $i$, and
--   $$Q_iD_i=0.$$
--
--   This discharges the mixing estimate exactly at the short-prefix boundary.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientChainWindows.lean, theorem at line 74](/home/krivi/internship/lean/Solutions/HKOT23AmbientChainWindows.lean:74) (source module Solutions.HKOT23AmbientChainWindows). Local boundary-adapted ambient-chain construction for the Nachtergaele martingale method, with doubled overlap width. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem HKOT23.BHH.ambientWindowGround_boundary (P : Fin N → E →L[ℂ] E) (ell : ℕ)
    (i : Fin N) (hi : i.val < 2*ell) :
    HKOT23.BHH.ambientWindowGround P ell i*HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) i=0 := by sorry
