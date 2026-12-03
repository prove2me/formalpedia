-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.op_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:06:21.227434+00:00
-- url     : https://prove2.me/submissions/7ac06325-5fcc-42fa-8769-4a3973024b69

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_82.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_ee.hex_fd.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M3__971b521a2d30
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_44.hex_fa.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M5
import Theorems.hex_77.hex_45.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M6__3aa74146ca8a
import Theorems.hex_e9.hex_09.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M7
import Theorems.hex_08.hex_08.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M8
import Theorems.hex_d4.hex_c7.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M9
import Theorems.hex_a9.hex_6b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gamma_zeta_nabla_cancel
import Theorems.hex_1e.hex_f0.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gamma_zeta_conj_cancel
import Theorems.hex_ef.hex_3c.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_s_zb
import Theorems.hex_ae.hex_8e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gamma_nabla_zeta_commutator
import Theorems.hex_fb.hex_7b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_alg_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (u v : ℂ) :
    (u - v) • (L.GG * L.m0 u * L.GG * L.l0 v - L.GG * L.l0 v * L.GG * L.m0 u) -
      L.GG * L.GG * (L.m0 v * L.l0 v - L.m0 u * L.l0 u) =
    (u - v) • (L.GG * L.GG * (L.nabs * L.nab - L.nab * L.nabs) +
      (1 + u + v) • (L.ζ * L.ζb - L.GG)) := by
  unfold R.LevelData.m0 R.LevelData.l0
  simp only [alg_mul, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, smul_mul_assoc,
    mul_smul_comm, mul_assoc, smul_add, smul_sub, smul_neg, neg_sub, neg_add]
  simp only [M1, M2, M3', M4, M5, M6', M7, M8, M9, gamma_zeta_nabla_cancel, gamma_zeta_conj_cancel, s_zb, gamma_nabla_zeta_commutator]
  module
end Formalism.FourierDecayAlt.P.NFx4.SX
