-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.inLie_aP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:52:25.587046+00:00
-- url     : https://prove2.me/submissions/3e4dd526-121f-48c3-afaf-6b65e445dc9d

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Theorems.hex_63.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_hpk_pw
import Theorems.hex_c7.hex_1d.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_pw_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
theorem _root_.solution {X : PI.Mx k r} (hX : PI.InLieHpk k r X) : PI.InLieHpk k r (aP X) := by
  have hX' : Xᴴ * Formalism.QuantumDeterminants.Hpk k r + Formalism.QuantumDeterminants.Hpk k r * X = 0 := hX
  show (aP X)ᴴ * Formalism.QuantumDeterminants.Hpk k r + Formalism.QuantumDeterminants.Hpk k r * aP X = 0
  unfold aP
  set P := Matrix.diagonal (pw k r)
  set H := Formalism.QuantumDeterminants.Hpk k r
  have hc : H * P = P * H := hpk_pw
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pw_star]
  have e1 : P * (Xᴴ * P) * H = P * (Xᴴ * H) * P := by
    rw [Matrix.mul_assoc P (Xᴴ * P) H, Matrix.mul_assoc Xᴴ P H, ← hc, ← Matrix.mul_assoc Xᴴ H P,
      ← Matrix.mul_assoc P (Xᴴ * H) P]
  have e2 : H * (P * X * P) = P * (H * X) * P := by
    rw [← Matrix.mul_assoc H (P * X) P, ← Matrix.mul_assoc H P X, hc, Matrix.mul_assoc P H X]
  rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hX', Matrix.mul_zero, Matrix.zero_mul]
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
