-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LieBracketMultiplication.dOp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:12:26.769348+00:00
-- url     : https://prove2.me/submissions/cd042e03-1e3a-462b-83f3-4f1edd0a3cdf

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LieBracketMultiplication
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P.LieBracketMultiplication
theorem _root_.solution (hπ : Qr.IsRepW k r z π) {X : Mx k r} (hX : InLieW k r z X) (s : ℝ) :
    dOp π ((s : ℂ) • X) = s • dOp π X := by
  unfold dOp
  have h := deriv_comp_mul_left s (fun u : ℝ => π (NormedSpace.exp ((u : ℂ) • X))) 0
  rw [mul_zero] at h
  rw [← h]
  congr 1
  funext t
  congr 2
  push_cast
  rw [smul_smul, mul_comm (t : ℂ) (s : ℂ)]
end Formalism.FourierDecayAlt.P.LieBracketMultiplication
