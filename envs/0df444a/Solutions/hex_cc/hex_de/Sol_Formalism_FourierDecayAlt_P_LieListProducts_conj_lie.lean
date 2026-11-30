-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LieListProducts.conj_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:39:59.110704+00:00
-- url     : https://prove2.me/submissions/77784e09-1e58-490d-a54c-4ff08f4dd331

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
import Theorems.hex_19.hex_9c.Thm_Formalism_FourierDecayAlt_P_Qx2_hpk_inv
import Theorems.hex_ae.hex_fe.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpk_inv
import Theorems.hex_d3.hex_94.Thm_Formalism_FourierDecayAlt_Q_QRR_hpk_inv
import Theorems.hex_5f.hex_c2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LieListProducts
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.LieListProducts
theorem _root_.solution {X : Mx k r} (hX : InLieW k r z X) : (Hpk k r)⁻¹ * Xᴴ * Hpk k r = -X := by
  have h : Xᴴ * Hpk k r = -(Hpk k r * X) := eq_neg_of_add_eq_zero_left hX.1.1
  rw [Qx8.hpk_inv, Matrix.mul_assoc, h, Matrix.mul_neg, ← Matrix.mul_assoc, WeylGroupFacts.hpk_sq, Matrix.one_mul]
end Formalism.FourierDecayAlt.P.LieListProducts
