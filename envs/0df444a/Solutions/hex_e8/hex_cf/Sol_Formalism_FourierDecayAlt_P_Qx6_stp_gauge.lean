-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.stp_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:23.297827+00:00
-- url     : https://prove2.me/submissions/1914a9e3-c992-4997-a435-71c6a0039f52

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {B : Type*} [Ring B] [Algebra ℂ B] {m : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (G P Pb C Ci Cb Cbi t00 t01 t10 t11 : B) (Y s : ℂ)
    (hP : P * G = G * (P + s • 1)) (hPb : Pb * G = G * (Pb + s • 1))
    (gC : Commute G C) (gCi : Commute G Ci) (gCb : Commute G Cb) (gCbi : Commute G Cbi)
    (g00 : Commute G t00) (g01 : Commute G t01) (g10 : Commute G t10) (g11 : Commute G t11)
    (c00 : Commute C t00) (c10 : Commute C t10) (ci01 : Commute Ci t01) (ci11 : Commute Ci t11)
    (cPb : Commute C Pb) (cCbi : Commute C Cbi) (cCb : Commute C Cb) (ciCbi : Commute Ci Cbi) :
    G * (((Y - s) • 1 - Pb) * t00 * ((Y + s) • 1 + P) + Cbi * t10 * ((Y + s) • 1 + P) +
        ((Y - s) • 1 - Pb) * Ci * t01 + Ci * Cbi * t11) =
      ((Y • 1 - Pb) * (t00 * (Y • 1 + P) + t01 * Ci) + Cbi * (t10 * (Y • 1 + P) + t11 * Ci)) * G ∧
    G * -(C * (((Y - s) • 1 - Pb) * t00 + Cbi * t10)) =
      ((Y • 1 - Pb) * (t00 * -C + t01 * 0) + Cbi * (t10 * -C + t11 * 0)) * G ∧
    G * -(Cb * (t00 * ((Y + s) • 1 + P) + Ci * t01)) =
      (-Cb * (t00 * (Y • 1 + P) + t01 * Ci) + 0 * (t10 * (Y • 1 + P) + t11 * Ci)) * G ∧
    G * (C * (Cb * t00)) = (-Cb * (t00 * -C + t01 * 0) + 0 * (t10 * -C + t11 * 0)) * G := by
  have a1 : G * ((Y + s) • 1 + P) = (Y • 1 + P) * G := by
    rw [add_mul, hP]
    simp only [mul_add, add_smul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  have a2 : G * ((Y - s) • 1 - Pb) = (Y • 1 - Pb) * G := by
    rw [sub_mul, hPb]
    simp only [mul_add, mul_sub, sub_smul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  have a3 : Commute C (Y • (1 : B) - Pb) := ((Commute.one_right C).smul_right Y).sub_right cPb
  generalize (Y + s) • (1 : B) + P = T1 at *
  generalize (Y - s) • (1 : B) - Pb = S1 at *
  generalize Y • (1 : B) + P = T0 at *
  generalize Y • (1 : B) - Pb = S0 at *
  have m : ∀ {X X' : B}, G * X = X' * G → ∀ Z : B, G * (X * Z) = X' * (G * Z) := fun h Z => by
    rw [← mul_assoc, h, mul_assoc]
  have n : ∀ {X X' : B}, Commute X X' → ∀ Z : B, X * (X' * Z) = X' * (X * Z) := fun h Z => by
    rw [← mul_assoc, h.eq, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul_add, add_mul, mul_assoc, m a1, m a2, a1, m gCi.eq, m gCbi.eq, m g00.eq, m g10.eq,
      g01.eq, g11.eq, n ci01, n ci11, n ciCbi, gCi.eq]
    abel
  · simp only [mul_add, add_mul, mul_assoc, mul_neg, neg_mul, mul_zero, zero_mul, add_zero, m a2, m gC.eq,
      m gCbi.eq, g00.eq, g10.eq, n a3, n cCbi, n c00, n c10, neg_add]
  · simp only [mul_add, add_mul, mul_assoc, mul_neg, neg_mul, mul_zero, zero_mul, add_zero, a1, m gCb.eq,
      m gCi.eq, m g00.eq, g01.eq, n ci01, neg_add]
  · simp only [mul_add, add_mul, mul_assoc, mul_neg, neg_mul, mul_zero, zero_mul, add_zero, neg_neg, neg_zero, m gC.eq,
      m gCb.eq, g00.eq, n cCb, n c00]
end Formalism.FourierDecayAlt.P.Qx6
